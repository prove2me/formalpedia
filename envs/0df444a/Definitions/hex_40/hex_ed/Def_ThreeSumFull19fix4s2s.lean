-- Prove2me | Definitions.hex_40.hex_ed.Def_ThreeSumFull19fix4s2s
-- name    : ThreeSumFull19fix4s2s
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T08:40:26.792877+00:00
-- url     : https://prove2.me/theorems/40ed911f-c81f-524c-b338-8382e3d39f4e
-- title:
--   ThreeSumFull19fix4s2s
-- statement:
--   ThreeSumFull19fix4s2s is a chunk in the three-sum development, the 19fix4s2 successor importing the published Def_ThreeSumFull19fix4t3d3s and Def_ThreeSumFull19fix4t3d2b modules (plus Mathlib). It develops the gathered positive mask arrays, positive expand and shared reporting bank data for the exact next-prefix lists in the subcubic three-sum algorithm.

import Definitions.hex_ad.hex_30.Def_ThreeSumFull19fix4t3d3s
import Definitions.hex_71.hex_20.Def_ThreeSumFull19fix4t3d2b

import Mathlib

set_option autoImplicit false

section
/-! unit: Submission.ThreeSum.LightReportingPositiveMasks (from Submission/Submission/ThreeSum/LightReportingPositiveMasks.lean) -/

/-! # Actual gathered positive mask arrays are the exact original next-prefix list -/

namespace ThreeSum.LightReportingPositiveMasks

open Light Finset ThreeSum.SubsetAddress
open BlockRows BlockIndexedQuery BlockForced StoredReporting GlobalEncoding LocalCoverBounds RawIncidences RawReporting
open LightBlockChildrenIndexed ReportingHostPositive

set_option maxHeartbeats 600000
set_option linter.unusedSectionVars false

theorem ofFn_getD_map {α β : Type*} (xs : List α) (fallback : α) (f : α → β) :
    List.ofFn (fun i : Fin xs.length => f (xs[i.val]?.getD fallback)) = xs.map f := by
  apply List.ext_getElem (by simp)
  intro i hi hi'
  have hi'' : i < xs.length := by simpa only [List.length_map] using hi'
  simp only [List.getElem_ofFn,List.getElem_map,List.getElem?_eq_getElem hi'',Option.getD_some]

variable {lim : Limits}
variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
  [DecidableEq α] [DecidableEq β] [DecidableEq γ]

def selectedIndices {h J k : ℕ} (I : Finset (RawItem h J α β γ))
    (w : Wanted h J α) (pre : List (Finset (Fin (512*h)))) (hk : k < J) : List ℕ :=
  LightReportingFilter.selected (fun i => prefixQuery I w (k+1) (childAt w.2.2 pre hk i)) (groupSize h)

theorem selected_index_lt {h J k : ℕ} (I : Finset (RawItem h J α β γ))
    (w : Wanted h J α) (pre : List (Finset (Fin (512*h)))) (hk : k < J)
    {i : ℕ} (hi : i < (selectedIndices I w pre hk).length) :
    (selectedIndices I w pre hk)[i]?.getD 0 < groupSize h := by
  rw [List.getElem?_eq_getElem hi,Option.getD_some]
  exact (LightReportingFilter.mem_selected _ _ _).mp (List.getElem_mem hi) |>.1

theorem program_meets {μ : ℕ → ℤ} {h J k indices srcL srcR dstL dstR d : ℕ}
    (I : Finset (RawItem h J α β γ)) (w : Wanted h J α)
    (pre : List (Finset (Fin (512*h)))) (hk : k < J)
    (hw : (lim.space : ℤ) ≤ lim.word)
    (hindices : indices+(selectedIndices I w pre hk).length ≤ lim.space)
    (hsrcL : srcL+groupSize h ≤ lim.space) (hsrcR : srcR+groupSize h ≤ lim.space)
    (hdstL : dstL+(selectedIndices I w pre hk).length ≤ lim.space)
    (hdstR : dstR+(selectedIndices I w pre hk).length ≤ lim.space)
    (hsepIL : Apart indices (selectedIndices I w pre hk).length dstL (selectedIndices I w pre hk).length)
    (hsepIR : Apart indices (selectedIndices I w pre hk).length dstR (selectedIndices I w pre hk).length)
    (hsepLL : Apart srcL (groupSize h) dstL (selectedIndices I w pre hk).length)
    (hsepRL : Apart srcR (groupSize h) dstL (selectedIndices I w pre hk).length)
    (hsepRR : Apart srcR (groupSize h) dstR (selectedIndices I w pre hk).length)
    (hsepOut : Apart dstL (selectedIndices I w pre hk).length dstR (selectedIndices I w pre hk).length)
    (hreadI : SegN μ indices (selectedIndices I w pre hk))
    (hreadL : SegN μ srcL ((childPrefixes w.2.2 pre hk).map fun next =>
      subsetMask (leftPrefix (k+1) (prefixRows (J := J) next))))
    (hreadR : SegN μ srcR ((childPrefixes w.2.2 pre hk).map fun next =>
      subsetMask (rightPrefix (k+1) (outputRows w.2.2) (prefixRows (J := J) next))))
    (hword : ((2^(J*(512*h)+1) : ℕ) : ℤ) ≤ lim.word) (hd : d < lim.depth) :
    Meets lim LightReportingGatherPair.program 1 d
      [indices,srcL,srcR,(selectedIndices I w pre hk).length,groupSize h,dstL,dstR]
      μ (LightReportingGatherPair.time (selectedIndices I w pre hk).length)
      (fun _ ν =>
        SegN ν dstL ((positiveChildren I w pre hk).map fun next =>
          subsetMask (leftPrefix (k+1) (prefixRows (J := J) next))) ∧
        SegN ν dstR ((positiveChildren I w pre hk).map fun next =>
          subsetMask (rightPrefix (k+1) (outputRows w.2.2) (prefixRows (J := J) next))) ∧
        SameOutside2 μ ν dstL (selectedIndices I w pre hk).length dstR (selectedIndices I w pre hk).length) := by
  let index : ℕ → ℕ := fun i => (selectedIndices I w pre hk)[i]?.getD 0
  let left : ℕ → ℤ := fun i => (subsetMask (leftPrefix (k+1) (prefixRows (J := J) (childAt w.2.2 pre hk i))) : ℤ)
  let right : ℕ → ℤ := fun i => (subsetMask (rightPrefix (k+1) (outputRows w.2.2)
    (prefixRows (J := J) (childAt w.2.2 pre hk i))) : ℤ)
  have hI (i : ℕ) (hi : i < (selectedIndices I w pre hk).length) : μ (indices+i) = (index i : ℤ) := by
    have hh := hreadI.getElem hi
    simpa only [index,List.getElem?_eq_getElem hi,Option.getD_some] using hh
  have hL (i : ℕ) (hi : i < groupSize h) : μ (srcL+i) = left i := by
    unfold left
    rw [childAt_eq_get w.2.2 pre hk i hi]
    have hh := hreadL.getElem (i := i) (by simpa only [List.length_map,childPrefixes_length] using hi)
    simpa only [List.getElem_map] using hh
  have hR (i : ℕ) (hi : i < groupSize h) : μ (srcR+i) = right i := by
    unfold right
    rw [childAt_eq_get w.2.2 pre hk i hi]
    have hh := hreadR.getElem (i := i) (by simpa only [List.length_map,childPrefixes_length] using hi)
    simpa only [List.getElem_map] using hh
  have hmask (U : Finset (Fin (J*(512*h)))) : |(subsetMask U : ℤ)| ≤ lim.word := by
    rw [Int.abs_natCast]
    exact (Int.ofNat_le.mpr ((subsetMask_isMask U).1.le.trans
      (Nat.pow_le_pow_right (by decide) (by omega)))).trans hword
  have hh := LightReportingGatherPair.program_meets (d := d) (μ := μ) index left right
    hw hindices hsrcL hsrcR hdstL hdstR hsepIL hsepIR hsepLL hsepRL hsepRR hsepOut
    (fun i hi => selected_index_lt I w pre hk hi) hI hL hR
    (fun _ _ => hmask _) (fun _ _ => hmask _) hd
  have heL : List.ofFn (fun i : Fin (selectedIndices I w pre hk).length => left (index i.val)) =
      (((positiveChildren I w pre hk).map fun next => subsetMask
        (leftPrefix (k+1) (prefixRows (J := J) next))).map fun x : ℕ => (x : ℤ)) := by
    rw [ofFn_getD_map (selectedIndices I w pre hk) 0 left]
    simp only [positiveChildren,selectedIndices,List.map_map,left,Function.comp_def]
  have heR : List.ofFn (fun i : Fin (selectedIndices I w pre hk).length => right (index i.val)) =
      (((positiveChildren I w pre hk).map fun next => subsetMask
        (rightPrefix (k+1) (outputRows w.2.2) (prefixRows (J := J) next))).map fun x : ℕ => (x : ℤ)) := by
    rw [ofFn_getD_map (selectedIndices I w pre hk) 0 right]
    simp only [positiveChildren,selectedIndices,List.map_map,right,Function.comp_def]
  rw [heL,heR] at hh
  exact hh

end ThreeSum.LightReportingPositiveMasks
end

section
/-! unit: Submission.ThreeSum.LightReportingPositiveExpand (from Submission/Submission/ThreeSum/LightReportingPositiveExpand.lean) -/

/-!
# Actual parent expansion returning compact positive-prefix mask arrays

All child construction, physical catalog lookup, exact querying, positive
selection, and aligned mask gathering are executed by this closed program.
Only the actual positive output intervals may change below child scratch.
-/

namespace ThreeSum.LightReportingPositiveExpand

open Light Finset ThreeSum.SubsetAddress ThreeSum.LightPascal
open BlockRows BlockIndex BlockMaskLayout BlockForced BlockEncoding BlockIndexedQuery StoredReporting
open GlobalEncoding LocalCoverBounds RawIncidences RawReporting RawPrefixCounts LightBlockQuery
open ReportingHostSuffix ReportingHostPrefixOrder LightReportingPrefixCatalog LightReportingSuffixCatalog
open ReportingHostMasks LightBlockChildrenIndexed ReportingHostPositive LightReportingPositiveMasks

set_option maxHeartbeats 2200000
set_option maxRecDepth 8000

variable {lim : Limits}
variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
  [DecidableEq α] [DecidableEq β] [DecidableEq γ]

def body (pExpand pGather : ℕ) : Stmt :=
  (Stmt.seq (
  .call pExpand [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10,v 11,v 12,v 13,v 14,v 15,v 16,
    v 17,v 18,v 19,v 20,v 21,v 22,v 23,v 24,v 25] 28 ) (Stmt.seq (
  .call pGather [v 23,v 7,v 8,v 28,v 21,v 26,v 27] 29 ) (
  .set 0 (v 28)
)))

def program : Program :=
  ReportingHostRelocation.program LightReportingCatalogExpand.program LightReportingGatherPair.program ++
    [body 46 48]

def time (h J k t : ℕ) : ℕ :=
  LightReportingCatalogExpand.time h J k t+LightReportingGatherPair.time (groupSize h)+120

abbrev KeptOutputs (μ ν : ℕ → ℤ) (bound outL outR n : ℕ) : Prop :=
  SameOn (fun i => i < bound ∧ Outside outL n i ∧ Outside outR n i) μ ν

theorem program_meets
    {μ : ℕ → ℤ} {h J k t baseL baseR boxCut boxBase indexBase ptrBase outL outR masks dstL dstR dst selected maskBase work depth : ℕ}
    (pMod shift : ℤ) (A : Finset α) (B : Finset β) (C : Finset γ)
    (a : α → ℤ) (b : β → ℤ) (c : γ → ℤ) (w : Wanted h J α)
    (pre : List (Finset (Fin (512*h)))) (hk : k < J) (hp : ValidPrefix w.2.2 k pre)
    (hkey : w.1 ∈ A ∧ globalModulus h J ∣
      (a w.1 % pMod+lift w.2.1*pMod+shift)-globalKey w.2.2)
    (hw : (lim.space : ℤ) ≤ lim.word)
    (hdataL : baseL+(width h J+1)*downsetCap (width h J) (sourceCut h J) ≤ outL)
    (hdataR : baseR+(width h J+1)*downsetCap (width h J) (sourceCut h J) ≤ outL)
    (hindex : indexBase+count h (k+1) ≤ outL) (hptr : ptrBase+count h (k+1) ≤ outL)
    (hboxesEnd : boxBase+count h (k+1)*stride (suffixStage J (512*h) (k+1)) boxCut ≤ outL)
    (houtL : outL+groupSize h ≤ outR) (houtR : outR+groupSize h ≤ masks)
    (hmasks : masks+groupSize h ≤ dstL) (hleft : dstL+groupSize h ≤ dstR)
    (hright : dstR+groupSize h ≤ dst) (hdst : dst+groupSize h ≤ selected)
    (hselected : selected+groupSize h ≤ maskBase)
    (hqueryMasks : maskBase+LightSparseQuery.queryItems (residualSize h J (k+1)) t ≤ work)
    (hspace : work+1+tableSize (width h J)+(width h J+1) ≤ lim.space)
    (hpowSpace : work+(2*width h J+2) ≤ lim.space)
    (hemodSpace : work+(Nat.log 2 (LightReportingCatalogLookup.valueBound (width h J) (count h (k+1))+1)+2) ≤ lim.space)
    (hword : (((width h J+1)*2^(width h J+1) : ℕ) : ℤ) ≤ lim.word)
    (hlookupWord : (LightReportingCatalogLookup.word (width h J) (count h (k+1)) : ℤ) ≤ lim.word)
    (hvalueWord : (LightSparseQuery.magnitudeBound (suffixStage J (512*h) (k+1)) (suffixStage J (512*h) (k+1))
      (residualSize h J (k+1)) t B.card C.card : ℤ) ≤ lim.word)
    (ht : t ≤ residualSize h J (k+1)+1) (hboxCut : boxCut ≤ residualSize h J (k+1))
    (hflags : residualSize h J (k+1)-t ≤ boxCut)
    (hstoredL : LightZetaStages.StoredThrough μ baseL (sourceCut h J)
      (leftSource pMod B b w.2.2) (width h J))
    (hstoredR : LightZetaStages.StoredThrough μ baseR (sourceCut h J)
      (rightSource pMod shift C c w.2.2) (width h J))
    (hindexData : ∃ S : List ℤ, Seg μ indexBase S ∧
      S.Perm (ReportingHostPackedCatalog.codes (ReportingHostPackedCatalog.prefixKey h J (k+1)) (count h (k+1))) ∧
      S.Pairwise (· ≤ ·))
    (hptrs : SegN μ ptrBase (List.ofFn fun i : Fin (count h (k+1)) =>
      boxBase+i.val*stride (suffixStage J (512*h) (k+1)) boxCut))
    (hboxes : ∀ i < count h (k+1), LightBoxStages.StoredThrough μ
      (boxBase+i*stride (suffixStage J (512*h) (k+1)) boxCut) boxCut
      (leafWeight (block_fit (Nat.succ_le_of_lt hk)) (leftSource pMod B b w.2.2) (rightSource pMod shift C c w.2.2)
        (suffixStage J (512*h) (k+1)) (preL h J (k+1) i) (preR h J (k+1) i))
      (suffixStage J (512*h) (k+1)))
    (hd : depth+2*width h J+16 ≤ lim.depth) :
    Meets lim program 49 depth
      [width h J,h,rowMask (outputRows w.2.2) ⟨k,hk⟩,
        subsetMask (leftPrefix k (prefixRows (J := J) pre)),
        subsetMask (rightPrefix k (outputRows w.2.2) (prefixRows (J := J) pre)),
        subsetMask (querySet k (outputRows w.2.2)),masks,dstL,dstR,work,
        sourceCut h J,suffixStage J (512*h) (k+1),(k+1)*h,residualSize h J (k+1),
        t,baseL,baseR,boxCut,indexBase,ptrBase,count h (k+1),groupSize h,dst,selected,maskBase,(k+1)*(512*h),outL,outR]
      μ (time h J k t)
      (fun r ν =>
        let pos := positiveChildren (rawOn h J pMod shift (A ×ˢ (B ×ˢ C)) a b c) w pre hk
        r = (pos.length : ℤ) ∧
        SegN ν outL (pos.map fun next => subsetMask (leftPrefix (k+1) (prefixRows (J := J) next))) ∧
        SegN ν outR (pos.map fun next =>
          subsetMask (rightPrefix (k+1) (outputRows w.2.2) (prefixRows (J := J) next))) ∧
        KeptOutputs μ ν masks outL outR pos.length) := by
  let I := rawOn h J pMod shift (A ×ˢ (B ×ˢ C)) a b c
  have hlen := LightReportingFilter.selected_length_le
    (fun i => prefixQuery I w (k+1) (childAt w.2.2 pre hk i)) (groupSize h)
  change (selectedIndices I w pre hk).length ≤ groupSize h at hlen
  have hposLen : (positiveChildren I w pre hk).length = (selectedIndices I w pre hk).length := by
    simp only [positiveChildren,selectedIndices,List.length_map]
  have hmaskWord : ((2^(width h J+1) : ℕ) : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr (Nat.le_mul_of_pos_left _ (by omega))).trans hword
  apply Meets.of_body (p := 49) (by rfl : program[49]? = some (body 46 48))
  unfold body time
  have he := ((LightReportingCatalogExpand.program_meets (depth := depth+1) (μ := μ)
    pMod shift A B C a b c w pre hk hp hkey hw (by omega) (by omega) (by omega) (by omega)
    (by omega) hmasks hleft hright hdst hselected hqueryMasks hspace hpowSpace hemodSpace hword hlookupWord
    hvalueWord ht hboxCut hflags hstoredL hstoredR hindexData hptrs hboxes (by omega)).append
      (LightReportingGatherPair.program.map
        (ReportingHostRelocation.relocate LightReportingCatalogExpand.program.length))).append [body 46 48]
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (he _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen he ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightReportingCatalogExpand.time, LightReportingGatherPair.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightReportingCatalogExpand.time, LightReportingGatherPair.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightReportingCatalogExpand.time, LightReportingGatherPair.time] <;> omega)
      on_goal -1 => (rintro found μ₁ ⟨hfound,hindices,hcounts,hchildren,hchildL,hchildR,hkeepExpand⟩; try with_unfolding_none refine Ends.skip ?_))
  change found = ((selectedIndices I w pre hk).length : ℤ) at hfound
  have htime : LightReportingGatherPair.time (selectedIndices I w pre hk).length ≤
      LightReportingGatherPair.time (groupSize h) := by
    unfold LightReportingGatherPair.time LightReportingGather.time
    omega
  have hg := ((ReportingHostRelocation.meets
    (LightReportingPositiveMasks.program_meets (d := depth+1) (μ := μ₁)
      (indices := selected) (srcL := dstL) (srcR := dstR) (dstL := outL) (dstR := outR)
      I w pre hk hw (by omega) (by omega) (by omega) (by omega) (by omega)
      (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega))
      (Or.inr (by omega)) (Or.inl (by omega)) hindices hchildL hchildR hmaskWord (by omega))
    LightReportingCatalogExpand.program).append [body 46 48]).mono_time htime
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hg _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hg ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hfound, LightReportingCatalogExpand.time, LightReportingGatherPair.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [hfound, LightReportingCatalogExpand.time, LightReportingGatherPair.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hfound, LightReportingCatalogExpand.time, LightReportingGatherPair.time] <;> omega)
      on_goal -1 => (rintro ret μ₂ ⟨hleftOut,hrightOut,hkeepGather⟩; try with_unfolding_none refine Ends.skip ?_))
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen ((selectedIndices I w pre hk).length : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hfound, LightReportingCatalogExpand.time, LightReportingGatherPair.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [hfound, LightReportingCatalogExpand.time, LightReportingGatherPair.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hfound, LightReportingCatalogExpand.time, LightReportingGatherPair.time] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  refine ⟨by simp [I,positiveChildren,selectedIndices],hleftOut,hrightOut,?_⟩
  intro i hi
  rw [hposLen] at hi
  exact (hkeepGather i ⟨hi.2.1,hi.2.2⟩).trans (hkeepExpand i hi.1)

theorem time_bound {h J k t : ℕ} (hk : k < J) (ht : t ≤ residualSize h J (k+1)+1) :
    time h J k t ≤
      26000*(width h J+1)^3*(LightSparseQuery.queryItems (residualSize h J (k+1)) t+1)*(groupSize h+1) := by
  have he := LightReportingCatalogExpand.time_bound hk ht
  have hg := LightReportingGatherPair.time_bound (groupSize h)
  have hp : 1 ≤ (width h J+1)^3*(LightSparseQuery.queryItems (residualSize h J (k+1)) t+1) :=
    Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hm := Nat.mul_le_mul_right (groupSize h+1) hp
  unfold time
  nlinarith

end ThreeSum.LightReportingPositiveExpand
end

section
/-! unit: Submission.ThreeSum.ReportingHostPositiveBatch (from Submission/Submission/ThreeSum/ReportingHostPositiveBatch.lean) -/

/-! # Exact ordered accumulation for the actual multi-parent reporting loop -/

namespace ThreeSum.ReportingHostPositiveBatch

open Finset BlockForced StoredReporting GlobalEncoding LocalCoverBounds RawIncidences RawReporting
open ReportingHostPositive

set_option linter.unusedSectionVars false

theorem flatMap_length_le {α β : Type*} (xs : List α) (f : α → List β) (G : ℕ)
    (hf : ∀ x ∈ xs, (f x).length ≤ G) : (xs.flatMap f).length ≤ xs.length*G := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      have hx := hf x (by simp)
      have ht := ih (fun y hy => hf y (by simp [hy]))
      simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.add_mul,Nat.one_mul]
      omega

variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
  [DecidableEq α] [DecidableEq β] [DecidableEq γ]

def parentAt {h : ℕ} (pres : List (List (Finset (Fin (512*h))))) (i : ℕ) := pres[i]?.getD []

theorem parentAt_eq_get {h i : ℕ} (pres : List (List (Finset (Fin (512*h))))) (hi : i < pres.length) :
    parentAt pres i = pres[i] := by simp only [parentAt,List.getElem?_eq_getElem hi,Option.getD_some]

def through {h J k : ℕ} (I : Finset (RawItem h J α β γ)) (w : Wanted h J α)
    (pres : List (List (Finset (Fin (512*h))))) (hk : k < J) (j : ℕ) :
    List (List (Finset (Fin (512*h)))) :=
  (pres.take j).flatMap (fun pre => positiveChildren I w pre hk)

theorem through_zero {h J k : ℕ} (I : Finset (RawItem h J α β γ)) (w : Wanted h J α)
    (pres : List (List (Finset (Fin (512*h))))) (hk : k < J) : through I w pres hk 0 = [] := by
  simp [through]

theorem through_succ {h J k j : ℕ} (I : Finset (RawItem h J α β γ)) (w : Wanted h J α)
    (pres : List (List (Finset (Fin (512*h))))) (hk : k < J) (hj : j < pres.length) :
    through I w pres hk (j+1) = through I w pres hk j ++ positiveChildren I w (parentAt pres j) hk := by
  rw [through,← List.take_append_getElem hj,List.flatMap_append,List.flatMap_singleton,parentAt_eq_get pres hj]
  rfl

theorem through_length_le {h J k j : ℕ} (I : Finset (RawItem h J α β γ)) (w : Wanted h J α)
    (pres : List (List (Finset (Fin (512*h))))) (hk : k < J) :
    (through I w pres hk j).length ≤ j*groupSize h := by
  exact (flatMap_length_le (pres.take j) (fun pre => positiveChildren I w pre hk) _
    (fun pre _ => positiveChildren_length_le I w pre hk)).trans
      (Nat.mul_le_mul_right _ (by simp only [List.length_take]; exact Nat.min_le_left _ _))

theorem through_all {h J k : ℕ} (I : Finset (RawItem h J α β γ)) (w : Wanted h J α)
    (pres : List (List (Finset (Fin (512*h))))) (hk : k < J) :
    through I w pres hk pres.length = pres.flatMap (fun pre => positiveChildren I w pre hk) := by
  simp only [through,List.take_length]

theorem parentAt_valid {h J k i : ℕ} (q : GlobalOutput h J)
    (pres : List (List (Finset (Fin (512*h))))) (hp : ∀ pre ∈ pres, ValidPrefix q k pre)
    (hi : i < pres.length) : ValidPrefix q k (parentAt pres i) := by
  rw [parentAt_eq_get pres hi]
  exact hp _ (List.getElem_mem hi)

end ThreeSum.ReportingHostPositiveBatch
end

section
/-! unit: Submission.ThreeSum.LightReportingFrontierStep (from Submission/Submission/ThreeSum/LightReportingFrontierStep.lean) -/

/-!
# Actual multi-parent reporting frontier step

The loop reads each stored parent mask pair, executes the complete positive
expansion, and appends only the returned positive masks to aligned output
arrays. The accumulated output is the literal ordered concatenation used by
the original raw-incidence reporting frontier.
-/

namespace ThreeSum.LightReportingFrontierStep

open Light Finset ThreeSum.SubsetAddress ThreeSum.LightPascal
open BlockRows BlockIndex BlockMaskLayout BlockForced BlockEncoding BlockIndexedQuery StoredReporting
open GlobalEncoding LocalCoverBounds RawIncidences RawReporting RawPrefixCounts LightBlockQuery
open ReportingHostSuffix ReportingHostPrefixOrder LightReportingPrefixCatalog LightReportingSuffixCatalog
open ReportingHostMasks LightBlockChildrenIndexed ReportingHostPositive ReportingHostPositiveBatch
open LightReportingPositiveExpand

set_option maxHeartbeats 3500000
set_option maxRecDepth 10000

variable {lim : Limits}
variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
  [DecidableEq α] [DecidableEq β] [DecidableEq γ]

def roundBody (pExpand : ℕ) : Stmt :=
  (Stmt.seq (
  .set 31 (M ((Expr.op Op.add (v 24 ) ( v 30)))) ) (Stmt.seq (
  .set 32 (M ((Expr.op Op.add (v 25 ) ( v 30)))) ) (Stmt.seq (
  .call pExpand [v 0,v 1,v 2,v 31,v 32,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10,v 11,v 12,
    v 13,v 14,v 15,v 16,v 17,v 18,v 19,v 20,v 21,v 22,v 23,(Expr.op Op.add (v 27 ) ( v 29)),(Expr.op Op.add (v 28 ) ( v 29))] 33 ) (
  .set 29 ((Expr.op Op.add (v 29 ) ( v 33)))
))))

def body (pExpand : ℕ) : Stmt :=
  (Stmt.seq (
  .set 29 (k 0) ) (Stmt.seq ( .for 30 (v 26) (roundBody pExpand) ) ( .set 0 (v 29)
)))

def program : Program := LightReportingPositiveExpand.program ++ [body 49]
def time (h J k t n : ℕ) : ℕ := n*(LightReportingPositiveExpand.time h J k t+200)+100

def Inv {h J k : ℕ} (μ : ℕ → ℤ) (I : Finset (RawItem h J α β γ)) (w : Wanted h J α)
    (pres : List (List (Finset (Fin (512*h))))) (hk : k < J)
    (t baseL baseR boxCut indexBase ptrBase inL inR outL outR masks dstL dstR dst selected maskBase work j : ℕ)
    (σ : State) : Prop :=
  ∃ (a b r : ℤ) (ν : ℕ → ℤ),
    σ = ⟨frame (([width h J,h,rowMask (outputRows w.2.2) ⟨k,hk⟩,subsetMask (querySet k (outputRows w.2.2)),
      masks,dstL,dstR,work,sourceCut h J,suffixStage J (512*h) (k+1),(k+1)*h,residualSize h J (k+1),
      t,baseL,baseR,boxCut,indexBase,ptrBase,count h (k+1),groupSize h,dst,selected,maskBase,(k+1)*(512*h),
      inL,inR,pres.length,outL,outR,(through I w pres hk j).length,j] : List ℕ).map
      (fun n => (n : ℤ)) ++ [a,b,r]),ν⟩ ∧
    SegN ν outL ((through I w pres hk j).map fun pre => subsetMask (leftPrefix (k+1) (prefixRows (J := J) pre))) ∧
    SegN ν outR ((through I w pres hk j).map fun pre =>
      subsetMask (rightPrefix (k+1) (outputRows w.2.2) (prefixRows (J := J) pre))) ∧
    KeptOutputs μ ν masks outL outR (through I w pres hk j).length

theorem program_meets
    {μ : ℕ → ℤ} {h J k t baseL baseR boxCut boxBase indexBase ptrBase inL inR outL outR masks dstL dstR dst selected maskBase work depth : ℕ}
    (pMod shift : ℤ) (A : Finset α) (B : Finset β) (C : Finset γ)
    (a : α → ℤ) (b : β → ℤ) (c : γ → ℤ) (w : Wanted h J α)
    (pres : List (List (Finset (Fin (512*h))))) (hk : k < J)
    (hp : ∀ pre ∈ pres, ValidPrefix w.2.2 k pre)
    (hkey : w.1 ∈ A ∧ globalModulus h J ∣
      (a w.1 % pMod+lift w.2.1*pMod+shift)-globalKey w.2.2)
    (hw : (lim.space : ℤ) ≤ lim.word)
    (hdataL : baseL+(width h J+1)*downsetCap (width h J) (sourceCut h J) ≤ outL)
    (hdataR : baseR+(width h J+1)*downsetCap (width h J) (sourceCut h J) ≤ outL)
    (hindex : indexBase+count h (k+1) ≤ outL) (hptr : ptrBase+count h (k+1) ≤ outL)
    (hboxesEnd : boxBase+count h (k+1)*stride (suffixStage J (512*h) (k+1)) boxCut ≤ outL)
    (hinL : inL+pres.length ≤ outL) (hinR : inR+pres.length ≤ outL)
    (houtL : outL+pres.length*groupSize h ≤ outR) (houtR : outR+pres.length*groupSize h ≤ masks)
    (hmasks : masks+groupSize h ≤ dstL) (hleft : dstL+groupSize h ≤ dstR)
    (hright : dstR+groupSize h ≤ dst) (hdst : dst+groupSize h ≤ selected)
    (hselected : selected+groupSize h ≤ maskBase)
    (hqueryMasks : maskBase+LightSparseQuery.queryItems (residualSize h J (k+1)) t ≤ work)
    (hspace : work+1+tableSize (width h J)+(width h J+1) ≤ lim.space)
    (hpowSpace : work+(2*width h J+2) ≤ lim.space)
    (hemodSpace : work+(Nat.log 2 (LightReportingCatalogLookup.valueBound (width h J) (count h (k+1))+1)+2) ≤ lim.space)
    (hword : (((width h J+1)*2^(width h J+1) : ℕ) : ℤ) ≤ lim.word)
    (hlookupWord : (LightReportingCatalogLookup.word (width h J) (count h (k+1)) : ℤ) ≤ lim.word)
    (hvalueWord : (LightSparseQuery.magnitudeBound (suffixStage J (512*h) (k+1)) (suffixStage J (512*h) (k+1))
      (residualSize h J (k+1)) t B.card C.card : ℤ) ≤ lim.word)
    (ht : t ≤ residualSize h J (k+1)+1) (hboxCut : boxCut ≤ residualSize h J (k+1))
    (hflags : residualSize h J (k+1)-t ≤ boxCut)
    (hstoredL : LightZetaStages.StoredThrough μ baseL (sourceCut h J)
      (leftSource pMod B b w.2.2) (width h J))
    (hstoredR : LightZetaStages.StoredThrough μ baseR (sourceCut h J)
      (rightSource pMod shift C c w.2.2) (width h J))
    (hindexData : ∃ S : List ℤ, Seg μ indexBase S ∧
      S.Perm (ReportingHostPackedCatalog.codes (ReportingHostPackedCatalog.prefixKey h J (k+1)) (count h (k+1))) ∧
      S.Pairwise (· ≤ ·))
    (hptrs : SegN μ ptrBase (List.ofFn fun i : Fin (count h (k+1)) =>
      boxBase+i.val*stride (suffixStage J (512*h) (k+1)) boxCut))
    (hboxes : ∀ i < count h (k+1), LightBoxStages.StoredThrough μ
      (boxBase+i*stride (suffixStage J (512*h) (k+1)) boxCut) boxCut
      (leafWeight (block_fit (Nat.succ_le_of_lt hk)) (leftSource pMod B b w.2.2) (rightSource pMod shift C c w.2.2)
        (suffixStage J (512*h) (k+1)) (preL h J (k+1) i) (preR h J (k+1) i))
      (suffixStage J (512*h) (k+1)))
    (hparentsL : SegN μ inL (pres.map fun pre => subsetMask (leftPrefix k (prefixRows (J := J) pre))))
    (hparentsR : SegN μ inR (pres.map fun pre =>
      subsetMask (rightPrefix k (outputRows w.2.2) (prefixRows (J := J) pre))))
    (hd : depth+2*width h J+17 ≤ lim.depth) :
    Meets lim program 50 depth
      [width h J,h,rowMask (outputRows w.2.2) ⟨k,hk⟩,subsetMask (querySet k (outputRows w.2.2)),
        masks,dstL,dstR,work,sourceCut h J,suffixStage J (512*h) (k+1),(k+1)*h,residualSize h J (k+1),
        t,baseL,baseR,boxCut,indexBase,ptrBase,count h (k+1),groupSize h,dst,selected,maskBase,(k+1)*(512*h),
        inL,inR,pres.length,outL,outR]
      μ (time h J k t pres.length)
      (fun r ν =>
        let next := pres.flatMap (fun pre => positiveChildren (rawOn h J pMod shift (A ×ˢ (B ×ˢ C)) a b c) w pre hk)
        r = (next.length : ℤ) ∧
        SegN ν outL (next.map fun pre => subsetMask (leftPrefix (k+1) (prefixRows (J := J) pre))) ∧
        SegN ν outR (next.map fun pre =>
          subsetMask (rightPrefix (k+1) (outputRows w.2.2) (prefixRows (J := J) pre))) ∧
        KeptOutputs μ ν masks outL outR next.length) := by
  let I := rawOn h J pMod shift (A ×ˢ (B ×ˢ C)) a b c
  obtain ⟨S,hseg,hperm,hsorted⟩ := hindexData
  have hlenS := hperm.length_eq.trans (ReportingHostPackedCatalog.codes_length _ _)
  have hGpos : 0 < groupSize h := Nat.choose_pos (by omega)
  have hNspace : pres.length ≤ lim.space :=
    (Nat.le_mul_of_pos_right _ hGpos).trans (by omega)
  have hmask (U : Finset (Fin (width h J))) : (subsetMask U : ℤ) ≤ lim.word := by
    have hpow : (2^(width h J) : ℕ) ≤ (width h J+1)*2^(width h J+1) :=
      (Nat.pow_le_pow_right (by decide) (by omega)).trans (Nat.le_mul_of_pos_left _ (by omega))
    exact (Int.ofNat_le.mpr ((subsetMask_isMask U).1.le.trans hpow)).trans hword
  apply Meets.of_body (p := 50) (by rfl : program[50]? = some (body 49))
  unfold body time
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (0 : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightReportingPositiveExpand.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightReportingPositiveExpand.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightReportingPositiveExpand.time] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  refine Ends.pieceThen (Ends.for (lim := lim) (P := program) (d := depth) (i := 30) (hi := v 26)
    (body := roundBody 49) (T := pres.length*(LightReportingPositiveExpand.time h J k t+180)+30)
    (Q := Inv μ I w pres hk t baseL baseR boxCut indexBase ptrBase inL inR outL outR masks dstL dstR dst selected maskBase work pres.length)
    (Inv μ I w pres hk t baseL baseR boxCut indexBase ptrBase inL inR outL outR masks dstL dstR dst selected maskBase work)
    pres.length (LightReportingPositiveExpand.time h J k t+160) ?start ?round ?done ?bound
    (hT := by (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega))))) ?after
  case start =>
    refine ⟨0,0,0,μ,?_,?_,?_,SameOn.refl⟩
    · simp [update_frame_setLocal,through_zero]
      exact (frame_append_zeros _ 3).symm
    · simp [through_zero,SegN]
    · simp [through_zero,SegN]
  case round =>
    rintro j _ hj _ ⟨left,right,ret,ν,rfl,houtLeft,houtRight,hkeep⟩
    have hlen := through_length_le (j := j) I w pres hk
    have hmul := Nat.mul_le_mul_right (groupSize h) (show j+1 ≤ pres.length by omega)
    have hcap : (through I w pres hk j).length+groupSize h ≤ pres.length*groupSize h := by
      simp only [Nat.add_mul,Nat.one_mul] at hmul
      omega
    have hGcap : groupSize h ≤ pres.length*groupSize h :=
      Nat.le_mul_of_pos_left _ (by omega)
    have hreadBelow (i : ℕ) (hi : i < outL) : ν i = μ i :=
      hkeep i ⟨by omega,Or.inl hi,Or.inl (by omega)⟩
    have hreadL : ν (inL+j) = (subsetMask (leftPrefix k (prefixRows (J := J) (parentAt pres j))) : ℤ) := by
      rw [hreadBelow _ (by omega),parentAt_eq_get pres hj]
      have hh := hparentsL.getElem (i := j) (by simpa only [List.length_map] using hj)
      simpa only [List.getElem_map] using hh
    have hreadR : ν (inR+j) =
        (subsetMask (rightPrefix k (outputRows w.2.2) (prefixRows (J := J) (parentAt pres j))) : ℤ) := by
      rw [hreadBelow _ (by omega),parentAt_eq_get pres hj]
      have hh := hparentsR.getElem (i := j) (by simpa only [List.length_map] using hj)
      simpa only [List.getElem_map] using hh
    have hlword := hmask (leftPrefix k (prefixRows (J := J) (parentAt pres j)))
    have hrword := hmask (rightPrefix k (outputRows w.2.2) (prefixRows (J := J) (parentAt pres j)))
    have hsourceL := LightSignedLeafBatch.storedThrough_of_on hstoredL
      (by intro i _ hi; exact hreadBelow i (hi.trans_le hdataL))
    have hsourceR := LightSignedLeafBatch.storedThrough_of_on hstoredR
      (by intro i _ hi; exact hreadBelow i (hi.trans_le hdataR))
    have hindexData' : ∃ S : List ℤ, Seg ν indexBase S ∧
        S.Perm (ReportingHostPackedCatalog.codes (ReportingHostPackedCatalog.prefixKey h J (k+1)) (count h (k+1))) ∧
        S.Pairwise (· ≤ ·) := by
      refine ⟨S,?_,hperm,hsorted⟩
      intro i hi
      exact (hreadBelow _ (by rw [hlenS] at hi; omega)).trans (hseg i hi)
    have hptrs' : SegN ν ptrBase (List.ofFn fun i : Fin (count h (k+1)) =>
        boxBase+i.val*stride (suffixStage J (512*h) (k+1)) boxCut) := by
      intro i hi
      have hi' : i < count h (k+1) := by simpa only [List.length_map,List.length_ofFn] using hi
      exact (hreadBelow _ (by omega)).trans (hptrs i hi)
    have hboxes' (i : ℕ) (hi : i < count h (k+1)) :=
      ReportingHostQueryBounds.boxStored_of_on (hboxes i hi) (by
        intro u _ hu
        exact hreadBelow u (hu.trans_le (ReportingHostCatalogSelection.selected_box_end hi hboxesEnd)))
    unfold roundBody
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (subsetMask (leftPrefix k (prefixRows (J := J) (parentAt pres j))) : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hreadL, LightReportingPositiveExpand.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [hreadL, LightReportingPositiveExpand.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hreadL, LightReportingPositiveExpand.time] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (subsetMask (rightPrefix k (outputRows w.2.2) (prefixRows (J := J) (parentAt pres j))) : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hreadR, LightReportingPositiveExpand.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [hreadR, LightReportingPositiveExpand.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hreadR, LightReportingPositiveExpand.time] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    have he := (LightReportingPositiveExpand.program_meets (depth := depth+1) (μ := ν) (k := k)
      (outL := outL+(through I w pres hk j).length) (outR := outR+(through I w pres hk j).length)
      pMod shift A B C a b c w (parentAt pres j) hk (parentAt_valid w.2.2 pres hp hj) hkey hw
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      hmasks hleft hright hdst hselected hqueryMasks hspace hpowSpace hemodSpace hword hlookupWord
      hvalueWord ht hboxCut hflags hsourceL hsourceR hindexData' hptrs' hboxes' (by omega)).append [body 49]
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (he _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen he ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightReportingPositiveExpand.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightReportingPositiveExpand.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightReportingPositiveExpand.time] <;> omega)
      on_goal -1 => (rintro found ν₂ ⟨hfound,hnewLeft,hnewRight,hkeepNew⟩; try with_unfolding_none refine Ends.skip ?_))
    change found = ((positiveChildren I w (parentAt pres j) hk).length : ℤ) at hfound
    change KeptOutputs ν ν₂ masks (outL+(through I w pres hk j).length)
      (outR+(through I w pres hk j).length) (positiveChildren I w (parentAt pres j) hk).length at hkeepNew
    have hstep := through_succ I w pres hk hj
    have hnextLen : (through I w pres hk (j+1)).length =
        (through I w pres hk j).length+(positiveChildren I w (parentAt pres j) hk).length := by
      rw [hstep,List.length_append]
    have hnextCap : (through I w pres hk (j+1)).length ≤ pres.length*groupSize h :=
      (through_length_le I w pres hk).trans hmul
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen ((through I w pres hk (j+1)).length : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hfound, hnextLen, LightReportingPositiveExpand.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [hfound, hnextLen, LightReportingPositiveExpand.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hfound, hnextLen, LightReportingPositiveExpand.time] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    refine ⟨by simp,(subsetMask (leftPrefix k (prefixRows (J := J) (parentAt pres j))) : ℤ),
      (subsetMask (rightPrefix k (outputRows w.2.2) (prefixRows (J := J) (parentAt pres j))) : ℤ),found,
      ν₂,?_,?_,?_,?_⟩
    · simp [update_frame_setLocal]
    · change Seg ν₂ outL (((through I w pres hk (j+1)).map fun pre =>
        subsetMask (leftPrefix (k+1) (prefixRows (J := J) pre))).map fun x : ℕ => (x : ℤ))
      rw [hstep,List.map_append,List.map_append,seg_append]
      refine ⟨?_,?_⟩
      · apply houtLeft.congr
        intro i hi
        have hi' : i < (through I w pres hk j).length := by simpa only [List.length_map] using hi
        exact hkeepNew _ ⟨by omega,Or.inl (by omega),Or.inl (by omega)⟩
      · simpa only [List.length_map] using hnewLeft
    · change Seg ν₂ outR (((through I w pres hk (j+1)).map fun pre =>
        subsetMask (rightPrefix (k+1) (outputRows w.2.2) (prefixRows (J := J) pre))).map fun x : ℕ => (x : ℤ))
      rw [hstep,List.map_append,List.map_append,seg_append]
      refine ⟨?_,?_⟩
      · apply houtRight.congr
        intro i hi
        have hi' : i < (through I w pres hk j).length := by simpa only [List.length_map] using hi
        exact hkeepNew _ ⟨by omega,Or.inr (by omega),Or.inl (by omega)⟩
      · simpa only [List.length_map] using hnewRight
    · intro i hi
      rw [hnextLen] at hi
      apply (hkeepNew i ⟨hi.1,?_,?_⟩).trans
      · exact hkeep i ⟨hi.1,by rcases hi.2.1 with h | h <;> omega,by rcases hi.2.2 with h | h <;> omega⟩
      · rcases hi.2.1 with h | h <;> omega
      · rcases hi.2.2 with h | h <;> omega
  case done =>
    intro σ _ hs
    exact hs
  case bound =>
    rintro j _ hj _ ⟨left,right,ret,ν,rfl,_,_,_⟩
    ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
  case after =>
    rintro _ ⟨left,right,ret,ν,rfl,houtLeft,houtRight,hkeep⟩
    have hlen := through_length_le (j := pres.length) I w pres hk
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen ((through I w pres hk pres.length).length : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightReportingPositiveExpand.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightReportingPositiveExpand.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightReportingPositiveExpand.time] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    have he := through_all I w pres hk
    refine ⟨by simp [he,I],?_,?_,?_⟩
    · simpa only [he] using houtLeft
    · simpa only [he] using houtRight
    · simpa only [he] using hkeep

theorem time_bound {h J k t n : ℕ} (hk : k < J) (ht : t ≤ residualSize h J (k+1)+1) :
    time h J k t n ≤
      27000*(width h J+1)^3*(LightSparseQuery.queryItems (residualSize h J (k+1)) t+1)*(groupSize h+1)*(n+1) := by
  have he := LightReportingPositiveExpand.time_bound hk ht
  have hp : 1 ≤ (width h J+1)^3*(LightSparseQuery.queryItems (residualSize h J (k+1)) t+1)*(groupSize h+1) :=
    Nat.one_le_iff_ne_zero.mpr (by positivity)
  unfold time
  nlinarith [Nat.mul_le_mul_left n he]

end ThreeSum.LightReportingFrontierStep
end

section
/-! unit: Submission.ThreeSum.ReportingHostLevelData (from Submission/Submission/ThreeSum/ReportingHostLevelData.lean) -/

/-!
# Exact retained catalog and scratch interfaces for the level loop

These records collect the memory assertions already produced by the actual
prefix-catalog constructor. They contain no assumed query procedure. The
query adapter below invokes the existing closed, verified catalog program.
-/

namespace ThreeSum.ReportingHostLevelData

open Light Finset ThreeSum.SubsetAddress ThreeSum.LightPascal
open BlockRows BlockForced BlockEncoding BlockIndexedQuery StoredReporting
open GlobalEncoding LocalCoverBounds RawIncidences RawReporting RawPrefixCounts LightBlockQuery
open ReportingHostSuffix ReportingHostPrefixOrder LightReportingPrefixCatalog LightReportingSuffixCatalog

set_option maxHeartbeats 1500000
set_option maxRecDepth 10000
set_option linter.unusedSectionVars false

structure Catalog where
  t : ℕ
  boxCut : ℕ
  boxBase : ℕ
  indexBase : ℕ
  ptrBase : ℕ

/-- The fields actually consumed by the level machine, including the computed
prefix count. The box base remains a semantic ownership bound. -/
def Catalog.record (D : Catalog) (h k : ℕ) : List ℕ :=
  [D.t,D.boxCut,D.indexBase,D.ptrBase,count h k]

variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
  [DecidableEq α] [DecidableEq β] [DecidableEq γ]

structure Sources {h J : ℕ} (μ : ℕ→ℤ) (pMod shift : ℤ) (B : Finset β) (C : Finset γ)
    (b : β→ℤ) (c : γ→ℤ) (q : GlobalOutput h J) (baseL baseR : ℕ) : Prop where
  left : LightZetaStages.StoredThrough μ baseL (sourceCut h J) (leftSource pMod B b q) (width h J)
  right : LightZetaStages.StoredThrough μ baseR (sourceCut h J) (rightSource pMod shift C c q) (width h J)

structure Stored {h J k : ℕ} (μ : ℕ→ℤ) (D : Catalog) (hk : k≤J)
    (pMod shift : ℤ) (B : Finset β) (C : Finset γ) (b : β→ℤ) (c : γ→ℤ)
    (q : GlobalOutput h J) : Prop where
  index : ∃ S : List ℤ, Seg μ D.indexBase S ∧
    S.Perm (ReportingHostPackedCatalog.codes (ReportingHostPackedCatalog.prefixKey h J k) (count h k)) ∧
    S.Pairwise (· ≤ ·)
  pointers : SegN μ D.ptrBase (List.ofFn fun i : Fin (count h k) =>
    D.boxBase+i.val*stride (suffixStage J (512*h) k) D.boxCut)
  boxes : ∀ i<count h k, LightBoxStages.StoredThrough μ
    (D.boxBase+i*stride (suffixStage J (512*h) k) D.boxCut) D.boxCut
    (leafWeight (block_fit hk) (leftSource pMod B b q) (rightSource pMod shift C c q)
      (suffixStage J (512*h) k) (preL h J k i) (preR h J k i)) (suffixStage J (512*h) k)

structure Bounds (h J k : ℕ) (D : Catalog) (baseL baseR stop : ℕ) : Prop where
  left : baseL+(width h J+1)*downsetCap (width h J) (sourceCut h J)≤ stop
  right : baseR+(width h J+1)*downsetCap (width h J) (sourceCut h J)≤ stop
  index : D.indexBase+count h k≤ stop
  pointers : D.ptrBase+count h k≤ stop
  boxes : D.boxBase+count h k*stride (suffixStage J (512*h) k) D.boxCut≤ stop

structure Scratch (lim : Limits) (h J k : ℕ) (D : Catalog) (bCard cCard maskBase work : ℕ) : Prop where
  masks : maskBase+LightSparseQuery.queryItems (residualSize h J k) D.t≤work
  space : work+1+tableSize (width h J)+(width h J+1)≤lim.space
  powers : work+(2*width h J+2)≤lim.space
  emod : work+(Nat.log 2 (LightReportingCatalogLookup.valueBound (width h J) (count h k)+1)+2)≤lim.space
  word : (((width h J+1)*2^(width h J+1) : ℕ) : ℤ)≤lim.word
  lookup : (LightReportingCatalogLookup.word (width h J) (count h k) : ℤ)≤lim.word
  values : (LightSparseQuery.magnitudeBound (suffixStage J (512*h) k) (suffixStage J (512*h) k)
    (residualSize h J k) D.t bCard cCard : ℤ)≤lim.word
  t : D.t≤residualSize h J k+1
  cut : D.boxCut≤residualSize h J k
  flags : residualSize h J k-D.t≤D.boxCut

theorem Bounds.mono {h J k baseL baseR stop stop' : ℕ} {D : Catalog}
    (H : Bounds h J k D baseL baseR stop) (hle : stop≤ stop') :
    Bounds h J k D baseL baseR stop' :=
  ⟨H.left.trans hle,H.right.trans hle,H.index.trans hle,H.pointers.trans hle,H.boxes.trans hle⟩

theorem Sources.of_kept {h J k baseL baseR stop : ℕ} {μ ν : ℕ→ℤ} {D : Catalog}
    {pMod shift : ℤ} {B : Finset β} {C : Finset γ} {b : β→ℤ} {c : γ→ℤ} {q : GlobalOutput h J}
    (H : Sources μ pMod shift B C b c q baseL baseR) (HB : Bounds h J k D baseL baseR stop)
    (hkeep : Kept μ ν stop) : Sources ν pMod shift B C b c q baseL baseR := by
  constructor
  · exact LightSignedLeafBatch.storedThrough_of_on H.left
      (by intro i _ hi; exact hkeep i (hi.trans_le HB.left))
  · exact LightSignedLeafBatch.storedThrough_of_on H.right
      (by intro i _ hi; exact hkeep i (hi.trans_le HB.right))

theorem Stored.of_kept {h J k baseL baseR stop : ℕ} {μ ν : ℕ→ℤ} {D : Catalog} {hk : k≤J}
    {pMod shift : ℤ} {B : Finset β} {C : Finset γ} {b : β→ℤ} {c : γ→ℤ} {q : GlobalOutput h J}
    (H : Stored μ D hk pMod shift B C b c q) (HB : Bounds h J k D baseL baseR stop)
    (hkeep : Kept μ ν stop) : Stored ν D hk pMod shift B C b c q := by
  obtain ⟨S,hs,hperm,hsort⟩ := H.index
  have hlen : S.length=count h k := hperm.length_eq.trans (ReportingHostPackedCatalog.codes_length _ _)
  constructor
  · refine ⟨S,?_,hperm,hsort⟩
    intro i hi
    exact (hkeep _ (by rw [hlen] at hi; have hh:=HB.index; omega)).trans (hs i hi)
  · intro i hi
    have hi' : i<count h k := by simpa only [List.length_map,List.length_ofFn] using hi
    exact (hkeep _ (by have hh:=HB.pointers; omega)).trans (H.pointers i hi)
  · intro i hi
    exact ReportingHostQueryBounds.boxStored_of_on (H.boxes i hi) (by
      intro u _ hu
      exact hkeep u (hu.trans_le (ReportingHostCatalogSelection.selected_box_end hi HB.boxes)))

theorem query_meets {lim : Limits} {μ : ℕ→ℤ} {h J k baseL baseR maskBase work depth : ℕ}
    {D : Catalog} (hk : k≤J) (pMod shift : ℤ) (A : Finset α) (B : Finset β) (C : Finset γ)
    (a : α→ℤ) (b : β→ℤ) (c : γ→ℤ) (w : Wanted h J α)
    (pre : List (Finset (Fin (512*h)))) (hp : ValidPrefix w.2.2 k pre)
    (hkey : w.1∈A ∧ globalModulus h J ∣ (a w.1%pMod+lift w.2.1*pMod+shift)-globalKey w.2.2)
    (hw : (lim.space : ℤ)≤lim.word)
    (HS : Sources μ pMod shift B C b c w.2.2 baseL baseR)
    (HC : Stored μ D hk pMod shift B C b c w.2.2)
    (HB : Bounds h J k D baseL baseR maskBase)
    (HW : Scratch lim h J k D B.card C.card maskBase work)
    (hd : depth+2*width h J+12≤lim.depth) :
    Meets lim LightReportingCatalogQuery.program 35 depth
      [width h J,sourceCut h J,suffixStage J (512*h) k,k*h,
        subsetMask (leftPrefix k (prefixRows (J := J) pre)),k*h,
        subsetMask (rightPrefix k (outputRows w.2.2) (prefixRows (J := J) pre)),
        suffixStage J (512*h) k,k*(512*h),residualSize h J k,subsetMask (querySet k (outputRows w.2.2)),
        D.t,baseL,baseR,D.boxCut,D.indexBase,D.ptrBase,count h k,maskBase,work]
      μ (LightReportingCatalogQuery.time h J k D.t)
      (fun r ν => r=(prefixQuery (rawOn h J pMod shift (A ×ˢ (B ×ˢ C)) a b c) w k pre : ℤ) ∧
        KeptBut μ ν work maskBase (LightSparseQuery.queryItems (residualSize h J k) D.t)) :=
  LightReportingCatalogQuery.program_meets pMod shift A B C a b c w pre hk hp hkey hw
    HB.left HB.right HB.index HB.pointers HB.boxes HW.masks HW.space HW.powers HW.emod
    HW.word HW.lookup HW.values HW.t HW.cut HW.flags HS.left HS.right HC.index HC.pointers HC.boxes hd

end ThreeSum.ReportingHostLevelData
end

section
/-! unit: Submission.ThreeSum.SharedReportingBankData (from Submission/Submission/ThreeSum/SharedReportingBankData.lean) -/

/-! # Exact retained cells of one shared reporting catalog -/

namespace ThreeSum.SharedReportingBankData

open Light SubsetAddress ReportingHostSuffix ReportingHostPrefixOrder
open LightReportingPrefixCatalog LightReportingSuffixCatalog ReportingHostLevelData

set_option maxHeartbeats 1500000
set_option maxRecDepth 9000

structure Tables {h J k : ℕ} (μ : ℕ → ℤ) (D : Catalog) (hk : k ≤ J)
    (f g : Finset (Fin (J*(512*h))) → ℤ) : Prop where
  index : ∃ S : List ℤ, Seg μ D.indexBase S ∧
    S.Perm (ReportingHostPackedCatalog.codes (ReportingHostPackedCatalog.prefixKey h J k) (count h k)) ∧
    S.Pairwise (· ≤ ·)
  pointers : SegN μ D.ptrBase (List.ofFn fun i : Fin (count h k) =>
    D.boxBase+i.val*stride ((J-k)*(512*h)) D.boxCut)
  boxes : ∀ i < count h k, LightBoxStages.StoredThrough μ
    (D.boxBase+i*stride ((J-k)*(512*h)) D.boxCut) D.boxCut
    (leafWeight (block_fit hk) f g ((J-k)*(512*h)) (preL h J k i) (preR h J k i))
    ((J-k)*(512*h))

structure Entry {h J k : ℕ} (μ : ℕ → ℤ) (record : ℕ) (D : Catalog) (hk : k ≤ J)
    (f g : Finset (Fin (J*(512*h))) → ℤ) : Prop where
  header : SegN μ record (D.record h k)
  tables : Tables μ D hk f g

theorem Tables.of_after {h J k low : ℕ} {μ ν : ℕ → ℤ} {D : Catalog} {hk : k ≤ J}
    {f g : Finset (Fin (J*(512*h))) → ℤ} (H : Tables μ D hk f g)
    (heq : ∀ a, low ≤ a → ν a=μ a)
    (hindex : low ≤ D.indexBase) (hptr : low ≤ D.ptrBase) (hbox : low ≤ D.boxBase) :
    Tables ν D hk f g := by
  obtain ⟨S,hs,hperm,hsort⟩ := H.index
  refine ⟨⟨S,?_,hperm,hsort⟩,?_,?_⟩
  · intro i hi
    exact (heq _ (by omega)).trans (hs i hi)
  · intro i hi
    exact (heq _ (by omega)).trans (H.pointers i hi)
  · intro i hi
    exact ReportingHostQueryBounds.boxStored_of_on (H.boxes i hi)
      (by intro a ha _; exact heq a (by omega))

theorem Tables.of_kept {h J k bound : ℕ} {μ ν : ℕ → ℤ} {D : Catalog} {hk : k ≤ J}
    {f g : Finset (Fin (J*(512*h))) → ℤ} (H : Tables μ D hk f g)
    (heq : Kept μ ν bound) (hindex : D.indexBase+count h k ≤ bound)
    (hptr : D.ptrBase+count h k ≤ bound)
    (hbox : D.boxBase+count h k*stride ((J-k)*(512*h)) D.boxCut ≤ bound) :
    Tables ν D hk f g := by
  obtain ⟨S,hs,hperm,hsort⟩ := H.index
  have hlen : S.length=count h k := hperm.length_eq.trans (ReportingHostPackedCatalog.codes_length _ _)
  refine ⟨⟨S,?_,hperm,hsort⟩,?_,?_⟩
  · intro i hi
    exact (heq _ (by rw [hlen] at hi; omega)).trans (hs i hi)
  · intro i hi
    have hi' : i < count h k := by simpa only [List.length_map,List.length_ofFn] using hi
    exact (heq _ (by omega)).trans (H.pointers i hi)
  · intro i hi
    exact ReportingHostQueryBounds.boxStored_of_on (H.boxes i hi) (by
      intro a _ ha
      exact heq a (ha.trans_le (ReportingHostCatalogSelection.selected_box_end hi hbox)))

theorem Entry.of_kept {h J k record bound : ℕ} {μ ν : ℕ → ℤ} {D : Catalog} {hk : k ≤ J}
    {f g : Finset (Fin (J*(512*h))) → ℤ} (H : Entry μ record D hk f g)
    (heq : Kept μ ν bound) (hrecord : record+5 ≤ bound)
    (hindex : D.indexBase+count h k ≤ bound) (hptr : D.ptrBase+count h k ≤ bound)
    (hbox : D.boxBase+count h k*stride ((J-k)*(512*h)) D.boxCut ≤ bound) :
    Entry ν record D hk f g := by
  refine ⟨?_,H.tables.of_kept heq hindex hptr hbox⟩
  intro i hi
  have hi' : i < 5 := by simpa only [Catalog.record,List.length_map,List.length_cons,List.length_nil] using hi
  exact (heq _ (by omega)).trans (H.header i hi)

theorem Tables.reporting {β γ : Type*} [Fintype β] [Fintype γ]
    [DecidableEq β] [DecidableEq γ] {h J k : ℕ} {μ : ℕ → ℤ} {D : Catalog} {hk : k ≤ J}
    (p shift : ℤ) (B : Finset β) (C : Finset γ) (b : β → ℤ) (c : γ → ℤ)
    (q : GlobalEncoding.GlobalOutput h J)
    (H : Tables μ D hk (BlockIndexedQuery.leftSource p B b q)
      (BlockIndexedQuery.rightSource p shift C c q)) :
    ReportingHostLevelData.Stored μ D hk p shift B C b c q :=
  ⟨H.index,H.pointers,H.boxes⟩

end ThreeSum.SharedReportingBankData
end

section
/-! unit: Submission.ThreeSum.LightSharedReportingEntry (from Submission/Submission/ThreeSum/LightSharedReportingEntry.lean) -/

/-!
# Load two retained source pointers and construct one shared catalog record

The two sources may come from independent B and C bands. The occurrence
code is already represented by the supplied physical pointer cells. This
program loads those cells, runs the complete existing catalog constructor,
reads its computed prefix count, and writes the five-cell level record.
-/

namespace ThreeSum.LightSharedReportingEntry

open Light SubsetAddress LightPascal ReportingHostSuffix ReportingHostPrefixOrder
open LightReportingPrefixCatalog LightReportingSuffixCatalog ReportingHostLevelData
open SharedReportingBankData

set_option maxHeartbeats 2400000
set_option maxRecDepth 12000

/-- The catalog's twenty-one arguments, with arguments 6 and 7 now source
pointer cells, followed by the exact switch and record destination. -/
def body (pCatalog : ℕ) : Stmt :=
  (Stmt.seq (
  .set 23 (M (v 6)) ) (Stmt.seq (
  .set 24 (M (v 7)) ) (Stmt.seq (
  .call pCatalog [v 0,v 1,v 2,v 3,v 4,v 5,v 23,v 24,v 8,v 9,v 10,v 11,
    v 12,v 13,v 14,v 15,v 16,v 17,v 18,v 19,v 20] 25 ) (Stmt.seq (
  .set 26 (M (v 25)) ) (Stmt.seq (
  .store (v 22) (v 21) ) (Stmt.seq (
  .store ((Expr.op Op.add (v 22 ) ( k 1))) (v 2) ) (Stmt.seq (
  .store ((Expr.op Op.add (v 22 ) ( k 2))) (v 20) ) (Stmt.seq (
  .store ((Expr.op Op.add (v 22 ) ( k 3))) (v 16) ) (Stmt.seq (
  .store ((Expr.op Op.add (v 22 ) ( k 4))) (v 26) ) (
  .set 0 (v 26)
))))))))))

def program : Program := LightReportingCatalogIndex.program ++ [body 51]

def time (h J k boxCut : ℕ) : ℕ := LightReportingCatalogIndex.time h J k boxCut+500

theorem program_length : program.length=53 := rfl

theorem program_meets {lim : Limits} {μ : ℕ → ℤ}
    {h J k cut boxCut baseL baseR cellL cellR srcS pairL pairR stageL stageR
      ptrBase boxBase maskBase indexBase work B D d t rec : ℕ}
    (hk : k ≤ J) (f g : Finset (Fin (J*(512*h))) → ℤ)
    (hw : (lim.space : ℤ) ≤ lim.word)
    (hcut : cut ≤ J*(512*h)) (hboxCut : boxCut ≤ (J-k)*(512*h))
    (hcellL : cellL < rec) (hcellR : cellR < rec)
    (hdataL : baseL+(J*(512*h)+1)*downsetCap (J*(512*h)) cut ≤ rec)
    (hdataR : baseR+(J*(512*h)+1)*downsetCap (J*(512*h)) cut ≤ rec)
    (hrec : rec+5 ≤ srcS)
    (hS : srcS+(512*h).choose h ≤ pairL)
    (hL : pairL+LightReportingPrefixArrays.localCount (512*h) h ≤ pairR)
    (hR : pairR+LightReportingPrefixArrays.localCount (512*h) h ≤ stageL)
    (hstageL : LightRadixKeys.space stageL (LightReportingPrefixArrays.localCount (512*h) h) k ≤ stageR)
    (hstageR : LightRadixKeys.space stageR (LightReportingPrefixArrays.localCount (512*h) h) k ≤ ptrBase)
    (hptr : ptrBase+count h k ≤ boxBase)
    (hbox : boxBase+count h k*stride ((J-k)*(512*h)) boxCut ≤ maskBase)
    (hmasks : maskBase+downsetCap ((J-k)*(512*h)) boxCut ≤ work)
    (hindex : maskBase ≤ indexBase) (hindexEnd : indexBase+count h k ≤ work)
    (hpairSpace : work+2*(512*h)+2 ≤ lim.space)
    (hspace : work+1+tableSize (J*(512*h))+(J*(512*h)+1) ≤ lim.space)
    (hsortSpace : work+count h k ≤ lim.space)
    (hpowWord : ((2^(512*h+1) : ℕ) : ℤ) ≤ lim.word)
    (hkeysWord : (LightRadixKeys.word (2^(512*h)) (2^(512*h)) k : ℤ) ≤ lim.word)
    (hword : (((J*(512*h)+1)*2^(J*(512*h)+1) : ℕ) : ℤ) ≤ lim.word)
    (hindexWord : (LightReportingSortedCatalog.word (J*(512*h)) (count h k) : ℤ) ≤ lim.word)
    (hvalueWord : (((2^((J-k)*(512*h))*
      ((2^((J-k)*(512*h))*B)*(2^((J-k)*(512*h))*D))) : ℕ) : ℤ) ≤ lim.word)
    (htWord : (t : ℤ) ≤ lim.word)
    (hpre : k*h+boxCut ≤ cut) (hf : ∀ S, S.card ≤ cut → |f S| ≤ B)
    (hg : ∀ S, S.card ≤ cut → |g S| ≤ D)
    (hleftRead : μ cellL=(baseL : ℤ)) (hrightRead : μ cellR=(baseR : ℤ))
    (hstoredL : LightZetaStages.StoredThrough μ baseL cut f (J*(512*h)))
    (hstoredR : LightZetaStages.StoredThrough μ baseR cut g (J*(512*h)))
    (hdPair : d+512*h+k+7 ≤ lim.depth) (hd : d+J*(512*h)+16 ≤ lim.depth)
    (hdSort : d+Nat.clog 2 (count h k)+4 ≤ lim.depth) :
    Meets lim program 52 d
      [J*(512*h),cut,boxCut,(J-k)*(512*h),(J-k)*(512*h),k*(512*h),cellL,cellR,
        512*h,h,k,srcS,pairL,pairR,stageL,stageR,ptrBase,boxBase,maskBase,work,indexBase,t,rec]
      μ (time h J k boxCut) (fun r ν =>
        r=(count h k : ℤ) ∧
        Entry ν rec ⟨t,boxCut,boxBase,indexBase,ptrBase⟩ hk f g ∧
        LightZetaStages.StoredThrough ν baseL cut f (J*(512*h)) ∧
        LightZetaStages.StoredThrough ν baseR cut g (J*(512*h)) ∧
        KeptBut μ ν srcS rec 5) := by
  have hstageOrder : stageL ≤ stageR := by unfold LightRadixKeys.space at hstageL; omega
  have hheaderBound : stageL+LightRadixKeys.offset
      (LightReportingPrefixArrays.localCount (512*h) h) k+1+count h k ≤ stageR := hstageL
  have hptrOrder : stageR ≤ ptrBase := by unfold LightRadixKeys.space at hstageR; omega
  have hsourceOrder : srcS ≤ ptrBase := by omega
  have hrecSpace : rec+5 ≤ lim.space := by omega
  have hcountSpace : count h k ≤ lim.space := by omega
  have hbaseLSpace : baseL ≤ lim.space := by omega
  have hbaseRSpace : baseR ≤ lim.space := by omega
  have hboxCutWord : (boxCut : ℤ) ≤ lim.word := by
    have hh : boxCut ≤ (J*(512*h)+1)*2^(J*(512*h)+1) := by
      have hV : (J-k)*(512*h) ≤ J*(512*h) := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
      have hp : 1 ≤ 2^(J*(512*h)+1) := Nat.one_le_pow _ _ (by decide)
      nlinarith
    exact (Int.ofNat_le.mpr hh).trans hword
  apply Meets.of_body (p := 52) (by rfl : program[52]?=some (body 51))
  unfold body time
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (baseL : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hleftRead, ]; first | omega | (ring_nf; omega)) | omega | (simp [hleftRead] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hleftRead] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (baseR : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hrightRead, ]; first | omega | (ring_nf; omega)) | omega | (simp [hrightRead] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hrightRead] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  have hc := (LightReportingCatalogIndex.program_meets (d := d+1) hk f g hw hcut hboxCut
    (by omega) (by omega) hS hL hR hstageL hstageR hptr hbox hmasks hindex hindexEnd
    hpairSpace hspace hsortSpace hpowWord hkeysWord hword hindexWord hvalueWord hpre hf hg
    hstoredL hstoredR (by omega) (by omega) (by omega)).append [body 51]
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hc _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hc ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      on_goal -1 => (rintro head ν₁ ⟨hhead,hcount,hptrs,hboxes,hsourceL,hsourceR,hindexData,hkeepCatalog⟩; try with_unfolding_none refine Ends.skip ?_))
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (count h k : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hhead, hcount, ]; first | omega | (ring_nf; omega)) | omega | (simp [hhead, hcount] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hhead, hcount] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.storeToThen rec (t : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.storeToThen (rec+1) (boxCut : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.storeToThen (rec+2) (indexBase : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.storeToThen (rec+3) (ptrBase : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.storeToThen (rec+4) (count h k : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (count h k : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  let ν₂ := Function.update (Function.update (Function.update (Function.update (Function.update ν₁ rec
    (t : ℤ)) (rec+1) (boxCut : ℤ)) (rec+2) (indexBase : ℤ)) (rec+3) (ptrBase : ℤ))
    (rec+4) (count h k : ℤ)
  have hbefore : Kept ν₁ ν₂ rec := by
    intro a ha
    dsimp only [ν₂]
    repeat' rw [Function.update_of_ne (by omega)]
  have hafter : ∀ a, rec+5 ≤ a → ν₂ a=ν₁ a := by
    intro a ha
    dsimp only [ν₂]
    repeat' rw [Function.update_of_ne (by omega)]
  have htables : Tables ν₁ (⟨t,boxCut,boxBase,indexBase,ptrBase⟩ : Catalog) hk f g :=
    ⟨hindexData,hptrs,hboxes⟩
  refine ⟨by simp,⟨?_,htables.of_after hafter (by dsimp only; omega)
    (by dsimp only; omega) (by dsimp only; omega)⟩,?_,?_,?_⟩
  · intro i hi
    have hi' : i < 5 := by simpa only [Catalog.record,List.length_map,List.length_cons,List.length_nil] using hi
    change ν₂ (rec+i)=_
    interval_cases i <;> simp [ν₂,Catalog.record]
  · exact LightSignedLeafBatch.storedThrough_of_on hsourceL
      (by intro a _ ha; exact hbefore a (ha.trans_le hdataL))
  · exact LightSignedLeafBatch.storedThrough_of_on hsourceR
      (by intro a _ ha; exact hbefore a (ha.trans_le hdataR))
  · intro a ⟨ha,houtside⟩
    change ν₂ a=μ a
    dsimp only [ν₂]
    repeat' rw [Function.update_of_ne (by rcases houtside with hl | hr <;> omega)]
    exact hkeepCatalog a ha

end ThreeSum.LightSharedReportingEntry
end

section
/-! unit: Submission.ThreeSum.SharedReportingBankLayout (from Submission/Submission/ThreeSum/SharedReportingBankLayout.lean) -/

/-!
# Exact compact layout for a shared reporting catalog cell

The local pair and prefix counts are retained exactly. Each cell reserves
the two prefix arrays, its pointer row, all suffix boxes, the sorted index,
and the polynomial scratch used by the existing constructor. Layout sums
are later computed by the bank setup loop.
-/

namespace ThreeSum.SharedReportingBankLayout

open Light SubsetAddress LightPascal LightReportingPrefixCatalog LightReportingSuffixCatalog

set_option maxHeartbeats 1400000
set_option maxRecDepth 9000

def localWidth (h : ℕ) : ℕ := 512*h
def width (h J : ℕ) : ℕ := J*localWidth h
def suffixWidth (h J k : ℕ) : ℕ := (J-k)*localWidth h
def localChoose (h : ℕ) : ℕ := (localWidth h).choose h
def localPairs (h : ℕ) : ℕ := LightReportingPrefixArrays.localCount (localWidth h) h
def prefixSpan (h k : ℕ) : ℕ := LightRadixKeys.offset (localPairs h) k+1+count h k
def cap (h J k boxCut : ℕ) : ℕ := downsetCap (suffixWidth h J k) boxCut

def pairL (base h : ℕ) : ℕ := base+localChoose h
def pairR (base h : ℕ) : ℕ := pairL base h+localPairs h
def stageL (base h : ℕ) : ℕ := pairR base h+localPairs h
def stageR (base h k : ℕ) : ℕ := stageL base h+prefixSpan h k
def pointers (base h k : ℕ) : ℕ := stageR base h k+prefixSpan h k
def boxes (base h k : ℕ) : ℕ := pointers base h k+count h k
def masks (base h J k boxCut : ℕ) : ℕ :=
  boxes base h k+count h k*stride (suffixWidth h J k) boxCut
def index (base h J k boxCut : ℕ) : ℕ := masks base h J k boxCut
def work (base h J k boxCut : ℕ) : ℕ := masks base h J k boxCut+cap h J k boxCut+count h k
def finish (base h J k boxCut : ℕ) : ℕ :=
  work base h J k boxCut+2*localWidth h+2+1+tableSize (width h J)+(width h J+1)+count h k
def cellSize (h J k boxCut : ℕ) : ℕ := finish 0 h J k boxCut

def catalog (base h J k boxCut t : ℕ) : ReportingHostLevelData.Catalog :=
  ⟨t,boxCut,boxes base h k,index base h J k boxCut,pointers base h k⟩

theorem stageR_eq (base h k : ℕ) :
    stageR base h k=LightRadixKeys.space (stageL base h) (localPairs h) k := by
  unfold stageR prefixSpan LightRadixKeys.space count localPairs localWidth
  omega

theorem pointers_eq (base h k : ℕ) :
    pointers base h k=LightRadixKeys.space (stageR base h k) (localPairs h) k := by
  unfold pointers prefixSpan LightRadixKeys.space count localPairs localWidth
  omega

theorem ordered (base h J k boxCut : ℕ) :
    base ≤ pairL base h ∧ pairL base h ≤ pairR base h ∧ pairR base h ≤ stageL base h ∧
      stageL base h ≤ stageR base h k ∧ stageR base h k ≤ pointers base h k ∧
      pointers base h k ≤ boxes base h k ∧ boxes base h k ≤ masks base h J k boxCut ∧
      masks base h J k boxCut ≤ work base h J k boxCut ∧
      work base h J k boxCut ≤ finish base h J k boxCut := by
  simp only [finish,work,masks,boxes,pointers,stageR,stageL,pairR,pairL]
  omega

theorem finish_add (base h J k boxCut : ℕ) :
    finish base h J k boxCut=base+cellSize h J k boxCut := by
  unfold cellSize finish work masks boxes pointers stageR stageL pairR pairL
  omega

theorem finish_pos (base h J k boxCut : ℕ) : base < finish base h J k boxCut := by
  have hh := ordered base h J k boxCut
  unfold finish
  omega

theorem index_end (base h J k boxCut : ℕ) :
    index base h J k boxCut+count h k ≤ work base h J k boxCut := by
  unfold index work
  omega

theorem cap_end (base h J k boxCut : ℕ) :
    masks base h J k boxCut+cap h J k boxCut ≤ work base h J k boxCut := by
  unfold work
  omega

theorem pair_scratch (base h J k boxCut : ℕ) :
    work base h J k boxCut+2*(512*h)+2 ≤ finish base h J k boxCut := by
  unfold finish localWidth
  omega

theorem table_scratch (base h J k boxCut : ℕ) :
    work base h J k boxCut+1+tableSize (J*(512*h))+(J*(512*h)+1) ≤
      finish base h J k boxCut := by
  unfold finish width localWidth
  omega

theorem sort_scratch (base h J k boxCut : ℕ) :
    work base h J k boxCut+count h k ≤ finish base h J k boxCut := by
  unfold finish
  omega

theorem downset_scratch {h J k : ℕ} (hk : k ≤ J) (base boxCut : ℕ) :
    base+tableSize ((J-k)*(512*h))+((J-k)*(512*h)+1) ≤ finish base h J k boxCut := by
  have hV : (J-k)*(512*h) ≤ J*(512*h) := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  have htable : tableSize ((J-k)*(512*h)) ≤ tableSize (J*(512*h)) := by
    exact Nat.pow_le_pow_left (Nat.add_le_add_right hV 1) 2
  have ho := ordered base h J k boxCut
  have hs := table_scratch base h J k boxCut
  omega

theorem reporting_bounds {h J k base baseL baseR cut stop : ℕ}
    (t boxCut : ℕ)
    (hleft : baseL+(J*(512*h)+1)*downsetCap (J*(512*h)) cut ≤ base)
    (hright : baseR+(J*(512*h)+1)*downsetCap (J*(512*h)) cut ≤ base)
    (hcut : cut=LightBlockQuery.sourceCut h J)
    (hstop : finish base h J k boxCut ≤ stop) :
    ReportingHostLevelData.Bounds h J k (catalog base h J k boxCut t) baseL baseR stop := by
  subst cut
  have ho := ordered base h J k boxCut
  have hi := index_end base h J k boxCut
  constructor
  · exact hleft.trans (by omega)
  · exact hright.trans (by omega)
  · change index base h J k boxCut+count h k ≤ stop
    omega
  · change pointers base h k+count h k ≤ stop
    have hh : boxes base h k ≤ stop := by omega
    exact hh
  · change boxes base h k+count h k*stride ((J-k)*(512*h)) boxCut ≤ stop
    have hm : masks base h J k boxCut ≤ stop := by omega
    exact hm

def levelOffset (h J : ℕ) (boxCut : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => levelOffset h J boxCut k+cellSize h J k (boxCut k)

theorem levelOffset_step (h J : ℕ) (boxCut : ℕ → ℕ) (k : ℕ) :
    levelOffset h J boxCut k ≤ levelOffset h J boxCut (k+1) := by
  rw [levelOffset]
  omega

theorem levelOffset_mono (h J : ℕ) (boxCut : ℕ → ℕ) : Monotone (levelOffset h J boxCut) :=
  monotone_nat_of_le_succ (levelOffset_step h J boxCut)

theorem finish_level (base h J k : ℕ) (boxCut : ℕ → ℕ) :
    finish (base+levelOffset h J boxCut k) h J k (boxCut k)=
      base+levelOffset h J boxCut (k+1) := by
  rw [finish_add,levelOffset]
  omega

end ThreeSum.SharedReportingBankLayout
end

section
/-! unit: Submission.ThreeSum.LightSharedReportingCell (from Submission/Submission/ThreeSum/LightSharedReportingCell.lean) -/

/-!
# Compute a suffix capacity and every address before constructing a catalog

The local binomial counts and current prefix count/span are scalar state
maintained by the surrounding bank loops. The compact suffix capacity is
computed here by the actual Pascal/downset routine. All remaining addresses
are computed arithmetically, and the existing entry constructor is called
exactly once. The return value is the next free payload address.
-/

namespace ThreeSum.LightSharedReportingCell

open Light SubsetAddress LightPascal ReportingHostPrefixOrder
open LightReportingPrefixCatalog LightReportingSuffixCatalog SharedReportingBankData
open SharedReportingBankLayout

set_option maxHeartbeats 2900000
set_option maxRecDepth 15000

/-- h,J,k,source pointer cells,t,boxCut,local choose/pair counts,current
prefix count/span,record destination,and first free payload cell. -/
def body (pSize pEntry : ℕ) : Stmt :=
  (Stmt.seq (
  .set 13 ((Expr.op Op.mul (k 512 ) ( v 0))) ) (Stmt.seq (
  .set 14 ((Expr.op Op.mul (v 1 ) ( v 13))) ) (Stmt.seq (
  .set 15 ((Expr.op Op.mul (((Expr.op Op.sub (v 1 ) ( v 2))) ) ( v 13))) ) (Stmt.seq (
  .call pSize [v 15,v 6,v 12] 16 ) (Stmt.seq (
  .set 17 ((Expr.op Op.add (v 12 ) ( v 7))) ) (Stmt.seq (
  .set 18 ((Expr.op Op.add (v 17 ) ( v 8))) ) (Stmt.seq (
  .set 19 ((Expr.op Op.add (v 18 ) ( v 8))) ) (Stmt.seq (
  .set 20 ((Expr.op Op.add (v 19 ) ( v 10))) ) (Stmt.seq (
  .set 21 ((Expr.op Op.add (v 20 ) ( v 10))) ) (Stmt.seq (
  .set 22 ((Expr.op Op.add (v 21 ) ( v 9))) ) (Stmt.seq (
  .set 23 ((Expr.op Op.mul (((Expr.op Op.add (v 15 ) ( k 1))) ) ( v 16))) ) (Stmt.seq (
  .set 24 ((Expr.op Op.add (v 22 ) ( (Expr.op Op.mul (v 9 ) ( v 23))))) ) (Stmt.seq (
  .set 25 ((Expr.op Op.add (Expr.op Op.add (v 24 ) ( v 16 )) ( v 9))) ) (Stmt.seq (
  .set 26 ((Expr.op Op.add (Expr.op Op.add (Expr.op Op.add (Expr.op Op.add (Expr.op Op.add (Expr.op Op.add (v 25 ) ( (Expr.op Op.mul (k 2 ) ( v 13)) )) ( k 2 )) ( k 1 )) (
    (Expr.op Op.mul (((Expr.op Op.add (v 14 ) ( k 1))) ) ( ((Expr.op Op.add (v 14 ) ( k 1))))) )) ( ((Expr.op Op.add (v 14 ) ( k 1))) )) ( v 9))) ) (Stmt.seq (
  .set 27 ((Expr.op Op.mul (Expr.op Op.mul (k 2 ) ( v 0 )) ( v 1))) ) (Stmt.seq (
  .call pEntry [v 14,v 27,v 6,v 15,v 15,(Expr.op Op.mul (v 2 ) ( v 13)),v 3,v 4,v 13,v 0,v 2,
    v 12,v 17,v 18,v 19,v 20,v 21,v 22,v 24,v 25,v 24,v 5,v 11] 28 ) (
  .set 0 (v 26)
)))))))))))))))))

def program : Program :=
  ReportingHostRelocation.program LightSharedReportingEntry.program LightDownsetSize.program ++
    [body 53 52]

def time (h J k boxCut : ℕ) : ℕ :=
  LightDownsetSize.time ((J-k)*(512*h))+LightSharedReportingEntry.time h J k boxCut+1500

theorem program_length : program.length=63 := rfl

theorem program_meets {lim : Limits} {μ : ℕ → ℤ}
    {h J k boxCut baseL baseR cellL cellR free rec B D d t : ℕ}
    (hk : k ≤ J) (f g : Finset (Fin (J*(512*h))) → ℤ)
    (hw : (lim.space : ℤ) ≤ lim.word)
    (hconstants : (512 : ℤ) ≤ lim.word)
    (hJWord : (J : ℤ) ≤ lim.word)
    (hboxCut : boxCut ≤ (J-k)*(512*h))
    (hcellL : cellL < rec) (hcellR : cellR < rec)
    (hdataL : baseL+(J*(512*h)+1)*downsetCap (J*(512*h)) (2*h*J) ≤ rec)
    (hdataR : baseR+(J*(512*h)+1)*downsetCap (J*(512*h)) (2*h*J) ≤ rec)
    (hrec : rec+5 ≤ free)
    (hspace : finish free h J k boxCut ≤ lim.space)
    (hpowWord : ((2^(512*h+1) : ℕ) : ℤ) ≤ lim.word)
    (hkeysWord : (LightRadixKeys.word (2^(512*h)) (2^(512*h)) k : ℤ) ≤ lim.word)
    (hword : (((J*(512*h)+1)*2^(J*(512*h)+1) : ℕ) : ℤ) ≤ lim.word)
    (hindexWord : (LightReportingSortedCatalog.word (J*(512*h)) (count h k) : ℤ) ≤ lim.word)
    (hvalueWord : (((2^((J-k)*(512*h))*
      ((2^((J-k)*(512*h))*B)*(2^((J-k)*(512*h))*D))) : ℕ) : ℤ) ≤ lim.word)
    (htWord : (t : ℤ) ≤ lim.word)
    (hpre : k*h+boxCut ≤ 2*h*J) (hf : ∀ S, S.card ≤ 2*h*J → |f S| ≤ B)
    (hg : ∀ S, S.card ≤ 2*h*J → |g S| ≤ D)
    (hleftRead : μ cellL=(baseL : ℤ)) (hrightRead : μ cellR=(baseR : ℤ))
    (hstoredL : LightZetaStages.StoredThrough μ baseL (2*h*J) f (J*(512*h)))
    (hstoredR : LightZetaStages.StoredThrough μ baseR (2*h*J) g (J*(512*h)))
    (hdPair : d+512*h+k+8 ≤ lim.depth) (hd : d+J*(512*h)+17 ≤ lim.depth)
    (hdSort : d+Nat.clog 2 (count h k)+5 ≤ lim.depth) :
    Meets lim program 62 d
      [h,J,k,cellL,cellR,t,boxCut,localChoose h,localPairs h,count h k,prefixSpan h k,rec,free]
      μ (time h J k boxCut) (fun r ν =>
        r=(finish free h J k boxCut : ℤ) ∧
        Entry ν rec (catalog free h J k boxCut t) hk f g ∧
        LightZetaStages.StoredThrough ν baseL (2*h*J) f (J*(512*h)) ∧
        LightZetaStages.StoredThrough ν baseR (2*h*J) g (J*(512*h)) ∧
        KeptBut μ ν free rec 5) := by
  have ho := ordered free h J k boxCut
  have hV : (J-k)*(512*h) ≤ J*(512*h) := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  have hcut : 2*h*J ≤ J*(512*h) := by nlinarith
  have hpairSpace := (pair_scratch free h J k boxCut).trans hspace
  have htableSpace := (table_scratch free h J k boxCut).trans hspace
  have hsortSpace := (sort_scratch free h J k boxCut).trans hspace
  have hW : J*(512*h)+1 ≤ lim.space := by omega
  have hL : 512*h ≤ lim.space := by omega
  have hN : count h k ≤ lim.space := by omega
  have hsizeSpace := (downset_scratch hk free boxCut).trans hspace
  have hsizeWord : ((((J-k)*(512*h)+1)*2^((J-k)*(512*h)+1) : ℕ) : ℤ) ≤ lim.word := by
    exact (Int.ofNat_le.mpr (Nat.mul_le_mul (Nat.add_le_add_right hV 1)
      (Nat.pow_le_pow_right (by decide) (Nat.add_le_add_right hV 1)))).trans hword
  have hprod : count h k*stride ((J-k)*(512*h)) boxCut ≤ lim.space := by
    have hm := ho.2.2.2.2.2.2.2.1
    unfold masks suffixWidth localWidth at hm
    omega
  have hstride : stride ((J-k)*(512*h)) boxCut ≤ lim.space := by
    have hn := count_pos h k
    exact (Nat.le_mul_of_pos_left _ hn).trans hprod
  have hcap : cap h J k boxCut ≤ lim.space := by
    have hm := ho.2.2.2.2.2.2.2.1
    have hh := cap_end free h J k boxCut
    omega
  have hwork : work free h J k boxCut ≤ lim.space := by omega
  have hsIndex := index_end free h J k boxCut
  have hstageL := stageR_eq free h k
  have hstageR := pointers_eq free h k
  have epairL : pairL free h=free+localChoose h := rfl
  have epairR : pairR free h=pairL free h+localPairs h := rfl
  have estageL : stageL free h=pairR free h+localPairs h := rfl
  have estageR : stageR free h k=stageL free h+prefixSpan h k := rfl
  have epointers : pointers free h k=stageR free h k+prefixSpan h k := rfl
  have eboxes : boxes free h k=pointers free h k+count h k := rfl
  have emasks : masks free h J k boxCut=boxes free h k+
      count h k*stride ((J-k)*(512*h)) boxCut := rfl
  have ework : work free h J k boxCut=masks free h J k boxCut+cap h J k boxCut+count h k := rfl
  have efinish : finish free h J k boxCut=work free h J k boxCut+2*(512*h)+2+1+
      tableSize (J*(512*h))+(J*(512*h)+1)+count h k := rfl
  have ecap : cap h J k boxCut=downsetCap ((J-k)*(512*h)) boxCut := rfl
  have hWWord : (J : ℤ)*(512*(h : ℤ)) ≤ lim.word := by
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using
      (Int.ofNat_le.mpr (show J*(512*h) ≤ lim.space by omega)).trans hw
  have hWNonneg : (0 : ℤ) ≤ (J : ℤ)*(512*(h : ℤ)) := by positivity
  have hWScalar : (J : ℤ)*(512*(h : ℤ))=((J*(512*h) : ℕ) : ℤ) := by push_cast; ring
  have etable : ((J : ℤ)*(512*(h : ℤ))+1)*((J : ℤ)*(512*(h : ℤ))+1)=
      (tableSize (J*(512*h)) : ℤ) := by simp only [tableSize,pow_two,Nat.cast_mul,
        Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
  have hVWord : ((J : ℤ)-(k : ℤ))*(512*(h : ℤ)) ≤ lim.word := by
    simpa only [Nat.cast_mul,Nat.cast_sub hk,Nat.cast_ofNat] using
      (Int.ofNat_le.mpr (show (J-k)*(512*h) ≤ lim.space by omega)).trans hw
  have hVNonneg : (0 : ℤ) ≤ ((J : ℤ)-(k : ℤ))*(512*(h : ℤ)) :=
    mul_nonneg (sub_nonneg.mpr (Int.ofNat_le.mpr hk)) (by positivity)
  have hVScalar : ((J-k : ℕ) : ℤ)*(512*(h : ℤ))=
      (((J-k)*(512*h) : ℕ) : ℤ) := by push_cast; ring
  have hcutWord : (2 : ℤ)*(h : ℤ)*(J : ℤ) ≤ lim.word := by
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using
      (Int.ofNat_le.mpr (show 2*h*J ≤ lim.space by omega)).trans hw
  have hcutNonneg : (0 : ℤ) ≤ (2 : ℤ)*(h : ℤ)*(J : ℤ) := by positivity
  have hprefWord : (k : ℤ)*(512*(h : ℤ)) ≤ lim.word :=
    (mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr hk) (by positivity)).trans hWWord
  have hprefNonneg : (0 : ℤ) ≤ (k : ℤ)*(512*(h : ℤ)) := by positivity
  apply Meets.of_body (p := 62) (by rfl : program[62]?=some (body 53 52))
  unfold body time
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (localWidth h : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, localWidth, ]; first | omega | (ring_nf; omega)) | omega | (simp [localWidth] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, localWidth] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (width h J : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, width, localWidth, ]; first | omega | (ring_nf; omega)) | omega | (simp [width, localWidth] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, width, localWidth] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (suffixWidth h J k : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, suffixWidth, localWidth, Nat.cast_sub hk, ]; first | omega | (ring_nf; omega)) | omega | (simp [suffixWidth, localWidth, Nat.cast_sub hk] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, suffixWidth, localWidth, Nat.cast_sub hk] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  have hsize := (ReportingHostRelocation.meets
    (LightDownsetSize.program_meets (μ := μ) (d := d+1) hw hsizeSpace hsizeWord hboxCut (by omega))
    LightSharedReportingEntry.program).append [body 53 52]
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hsize _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hsize ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, suffixWidth, localWidth, ]; first | omega | (ring_nf; omega)) | omega | (simp [suffixWidth, localWidth] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, suffixWidth, localWidth] <;> omega)
      on_goal -1 => (rintro c ν₁ ⟨hc,hkeepSize⟩; try with_unfolding_none refine Ends.skip ?_))
  have estride : (((J-k : ℕ) : ℤ)*(512*(h : ℤ))+1)*c=
      (stride ((J-k)*(512*h)) boxCut : ℤ) := by
    rw [hc]
    simp only [stride,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
  rw [hc] at estride
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (pairL free h : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, pairL, ]; first | omega | (ring_nf; omega)) | omega | (simp [pairL] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, pairL] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (pairR free h : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, pairR, ]; first | omega | (ring_nf; omega)) | omega | (simp [pairR] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, pairR] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (stageL free h : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, stageL, ]; first | omega | (ring_nf; omega)) | omega | (simp [stageL] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, stageL] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (stageR free h k : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, stageR, ]; first | omega | (ring_nf; omega)) | omega | (simp [stageR] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, stageR] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (pointers free h k : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, pointers, ]; first | omega | (ring_nf; omega)) | omega | (simp [pointers] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, pointers] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (boxes free h k : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, boxes, ]; first | omega | (ring_nf; omega)) | omega | (simp [boxes] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, boxes] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (stride ((J-k)*(512*h)) boxCut : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hc, stride, cap, suffixWidth, localWidth, ]; first | omega | (ring_nf; omega)) | omega | (simp [hc, stride, cap, suffixWidth, localWidth] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hc, stride, cap, suffixWidth, localWidth] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (masks free h J k boxCut : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, masks, suffixWidth, localWidth, ]; first | omega | (ring_nf; omega)) | omega | (simp [masks, suffixWidth, localWidth] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, masks, suffixWidth, localWidth] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (work free h J k boxCut : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hc, work, cap, suffixWidth, localWidth, ]; first | omega | (ring_nf; omega)) | omega | (simp [hc, work, cap, suffixWidth, localWidth] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hc, work, cap, suffixWidth, localWidth] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (finish free h J k boxCut : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, finish, width, localWidth, tableSize, pow_two, ]; first | omega | (ring_nf; omega)) | omega | (simp [finish, width, localWidth, tableSize, pow_two] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, finish, width, localWidth, tableSize, pow_two] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (2*h*J : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  have hsourceL : LightZetaStages.StoredThrough ν₁ baseL (2*h*J) f (J*(512*h)) :=
    LightSignedLeafBatch.storedThrough_of_on hstoredL
      (by intro a _ ha; exact hkeepSize a (by omega))
  have hsourceR : LightZetaStages.StoredThrough ν₁ baseR (2*h*J) g (J*(512*h)) :=
    LightSignedLeafBatch.storedThrough_of_on hstoredR
      (by intro a _ ha; exact hkeepSize a (by omega))
  have hreadL : ν₁ cellL=(baseL : ℤ) := (hkeepSize cellL (by omega)).trans hleftRead
  have hreadR : ν₁ cellR=(baseR : ℤ) := (hkeepSize cellR (by omega)).trans hrightRead
  have he := ((LightSharedReportingEntry.program_meets (d := d+1) (srcS := free)
    (pairL := pairL free h) (pairR := pairR free h)
    (stageL := stageL free h) (stageR := stageR free h k)
    (ptrBase := pointers free h k) (boxBase := boxes free h k)
    (maskBase := masks free h J k boxCut) (indexBase := index free h J k boxCut)
    (work := work free h J k boxCut) (t := t) hk f g hw hcut hboxCut hcellL hcellR hdataL hdataR hrec
    (by rfl) (by rfl) (by rfl) hstageL.symm.le hstageR.symm.le
    (by rfl) (by rfl) (cap_end free h J k boxCut) (by rfl) hsIndex
    hpairSpace htableSpace hsortSpace hpowWord hkeysWord hword hindexWord hvalueWord htWord hpre hf hg
    hreadL hreadR hsourceL hsourceR (by omega) (by omega) (by omega)).append
      (LightDownsetSize.program.map (ReportingHostRelocation.relocate LightSharedReportingEntry.program.length))).append
        [body 53 52]
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (he _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen he ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, width, localWidth, suffixWidth, index, ]; first | omega | (ring_nf; omega)) | omega | (simp [width, localWidth, suffixWidth, index] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, width, localWidth, suffixWidth, index] <;> omega)
      on_goal -1 => (rintro result ν₂ ⟨_,hentry,hsourceL',hsourceR',hkeepEntry⟩; try with_unfolding_none refine Ends.skip ?_))
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (finish free h J k boxCut : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  refine ⟨by simp,hentry,hsourceL',hsourceR',?_⟩
  intro a ⟨ha,houtside⟩
  exact (hkeepEntry a ⟨ha,houtside⟩).trans (hkeepSize a ha)

end ThreeSum.LightSharedReportingCell
end

section
/-! unit: Submission.ThreeSum.SharedReportingBankMemory (from Submission/Submission/ThreeSum/SharedReportingBankMemory.lean) -/

/-! # Retain earlier shared catalogs while appending a later metadata record -/

namespace ThreeSum.SharedReportingBankData

open Light SubsetAddress ReportingHostSuffix ReportingHostPrefixOrder
open LightReportingPrefixCatalog LightReportingSuffixCatalog ReportingHostLevelData

theorem Tables.of_window {h J k low bound : ℕ} {μ ν : ℕ → ℤ}
    {D : Catalog} {hk : k ≤ J} {f g : Finset (Fin (J*(512*h))) → ℤ}
    (H : Tables μ D hk f g) (heq : ∀ a, low ≤ a → a < bound → ν a=μ a)
    (hindexLow : low ≤ D.indexBase) (hptrLow : low ≤ D.ptrBase)
    (hboxLow : low ≤ D.boxBase) (hindex : D.indexBase+count h k ≤ bound)
    (hptr : D.ptrBase+count h k ≤ bound)
    (hbox : D.boxBase+count h k*stride ((J-k)*(512*h)) D.boxCut ≤ bound) :
    Tables ν D hk f g := by
  obtain ⟨S,hs,hperm,hsort⟩ := H.index
  have hlen : S.length=count h k :=
    hperm.length_eq.trans (ReportingHostPackedCatalog.codes_length _ _)
  refine ⟨⟨S,?_,hperm,hsort⟩,?_,?_⟩
  · intro i hi
    exact (heq _ (by omega) (by rw [hlen] at hi; omega)).trans (hs i hi)
  · intro i hi
    have hi' : i < count h k := by simpa only [List.length_map,List.length_ofFn] using hi
    exact (heq _ (by omega) (by omega)).trans (H.pointers i hi)
  · intro i hi
    exact ReportingHostQueryBounds.boxStored_of_on (H.boxes i hi) (by
      intro a ha hb
      exact heq a (by omega)
        (hb.trans_le (ReportingHostCatalogSelection.selected_box_end hi hbox)))

theorem Entry.of_later {h J k record nextRecord low bound : ℕ} {μ ν : ℕ → ℤ}
    {D : Catalog} {hk : k ≤ J} {f g : Finset (Fin (J*(512*h))) → ℤ}
    (H : Entry μ record D hk f g) (heq : KeptBut μ ν bound nextRecord 5)
    (hrecord : record+5 ≤ nextRecord) (hnext : nextRecord+5 ≤ low)
    (hlow : low ≤ bound) (hindexLow : low ≤ D.indexBase)
    (hptrLow : low ≤ D.ptrBase) (hboxLow : low ≤ D.boxBase)
    (hindex : D.indexBase+count h k ≤ bound) (hptr : D.ptrBase+count h k ≤ bound)
    (hbox : D.boxBase+count h k*stride ((J-k)*(512*h)) D.boxCut ≤ bound) :
    Entry ν record D hk f g := by
  refine ⟨?_,H.tables.of_window (fun a ha hb => heq a ⟨hb,Or.inr (by omega)⟩)
    hindexLow hptrLow hboxLow hindex hptr hbox⟩
  intro i hi
  have hi' : i < 5 := by
    simpa only [Catalog.record,List.length_map,List.length_cons,List.length_nil] using hi
  exact (heq _ ⟨by omega,Or.inl (by omega)⟩).trans (H.header i hi)

end ThreeSum.SharedReportingBankData
end

section
/-! unit: Submission.ThreeSum.LightSwitchBounds (from Submission/Submission/ThreeSum/LightSwitchBounds.lean) -/

/-!
# Finite scalar bounds and minimality for the executed cubic switch

These are the exact cleared integer comparisons of `Switch.switchIndex`.
No real arithmetic is executed by the eventual program.
-/

namespace ThreeSum.LightSwitch

open Light

set_option maxHeartbeats 1800000

def left (J j r : ℕ) : ℕ := (291*J+1000*j)*r*r*r
def cubic (r q : ℕ) : ℕ := q*(799*r*r+q*(72*r+24*q))
def factor (J j : ℕ) : ℕ := 10*(J-j)
def word (J r : ℕ) : ℕ := (J+r+1001)^64

theorem cubic_eq (r q : ℕ) : cubic r q=Switch.cubicNumerator r q := by
  unfold cubic Switch.cubicNumerator
  ring

theorem accepts_iff (J j r q : ℕ) :
    Switch.accepts J j r q ↔ left J j r ≤ factor J j*cubic r q := by
  have hl : left J j r=(291*J+1000*j)*r^3 := by unfold left; ring
  rw [hl,cubic_eq]
  rfl

theorem before_rejects {J j r q : ℕ}
    (hne : (Switch.candidates J j r).Nonempty) (hq : q < Switch.switchIndex J j r) :
    factor J j*cubic r q < left J j r := by
  have hb := (Switch.mem_candidates.mp (Switch.switchIndex_mem hne)).1
  have hno : ¬ Switch.accepts J j r q := by
    intro h
    have hm := Switch.switchIndex_le (Switch.mem_candidates.mpr ⟨by omega,h⟩)
    omega
  rw [accepts_iff] at hno
  omega

theorem at_accepts {J j r : ℕ} (hne : (Switch.candidates J j r).Nonempty) :
    left J j r ≤ factor J j*cubic r (Switch.switchIndex J j r) :=
  (accepts_iff _ _ _ _).mp (Switch.mem_candidates.mp (Switch.switchIndex_mem hne)).2

theorem index_le_residual {J j r : ℕ} (hne : (Switch.candidates J j r).Nonempty) :
    Switch.switchIndex J j r ≤ r :=
  (Switch.mem_candidates.mp (Switch.switchIndex_mem hne)).1.trans (Nat.div_le_self _ _)

theorem actual_candidates_nonempty {n j : ℕ} (hj : j ≤ Switch.terminalDepth n) :
    (Switch.candidates (Scales.blockCount (Scales.inputBits n)) j
      (Switch.residualSize n j)).Nonempty := by
  by_cases hz : Switch.residualSize n j=0
  · refine ⟨0,Switch.mem_candidates.mpr ⟨by omega,?_⟩⟩
    simp [Switch.accepts,Switch.cubicNumerator,hz]
  · have hJ : 0 < Scales.blockCount (Scales.inputBits n) := by
      have hh := Switch.actual_depth_condition hj
      unfold Switch.residualSize at hz
      by_contra h
      have he : Scales.blockCount (Scales.inputBits n)=0 := by omega
      simp [he] at hz
    exact Switch.candidates_nonempty hJ (Switch.actual_depth_condition hj)
      (by omega) (Switch.actual_residual_even n j)

end ThreeSum.LightSwitch
end


