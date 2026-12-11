-- Prove2me | Definitions.hex_fc.hex_39.Def_ThreeSumFull19fix4t3b2
-- name    : ThreeSumFull19fix4t3b2
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T07:39:25.169816+00:00
-- url     : https://prove2.me/theorems/fc399008-1c34-5aa4-967d-2a377144d69c
-- title:
--   ThreeSumFull19fix4t3b2
-- statement:
--   ThreeSumFull19fix4t3b2 is a chunk in the ThreeSum development, successor of the published ThreeSumFull19fix4t3b1 chunk. It continues the finer-split repair of the giant LightReportingCatalogExpand program_meets argument at focus and have boundaries.

import Definitions.hex_8f.hex_25.Def_ThreeSumFull19fix4t3b1

import Mathlib

set_option autoImplicit false

section
/-! unit: Submission.ThreeSum.LightReportingCatalogExpand (stage 2 of 3: second call stage) -/

namespace ThreeSum.LightReportingCatalogExpand

open Light Finset ThreeSum.SubsetAddress ThreeSum.LightPascal
open BlockRows BlockIndex BlockMaskLayout BlockForced BlockEncoding BlockIndexedQuery StoredReporting
open GlobalEncoding LocalCoverBounds RawIncidences RawReporting RawPrefixCounts LightBlockQuery
open ReportingHostSuffix ReportingHostPrefixOrder LightReportingPrefixCatalog LightReportingSuffixCatalog
open ReportingHostMasks LightBlockChildrenIndexed

set_option maxHeartbeats 2000000
set_option maxRecDepth 8000

variable {lim : Limits}
variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
  [DecidableEq α] [DecidableEq β] [DecidableEq γ]

theorem program_meets_stage2
    {μ : ℕ → ℤ} {h J k t baseL baseR boxCut boxBase indexBase ptrBase masks dstL dstR dst selected maskBase work depth : ℕ}
    (pMod shift : ℤ) (A : Finset α) (B : Finset β) (C : Finset γ)
    (a : α → ℤ) (b : β → ℤ) (c : γ → ℤ) (w : Wanted h J α)
    (pre : List (Finset (Fin (512*h)))) (hk : k < J) (hp : ValidPrefix w.2.2 k pre)
    (hkey : w.1 ∈ A ∧ globalModulus h J ∣
      (a w.1 % pMod+lift w.2.1*pMod+shift)-globalKey w.2.2)
    (hw : (lim.space : ℤ) ≤ lim.word)
    (hdataL : baseL+(width h J+1)*downsetCap (width h J) (sourceCut h J) ≤ masks)
    (hdataR : baseR+(width h J+1)*downsetCap (width h J) (sourceCut h J) ≤ masks)
    (hindex : indexBase+count h (k+1) ≤ masks) (hptr : ptrBase+count h (k+1) ≤ masks)
    (hboxesEnd : boxBase+count h (k+1)*stride (suffixStage J (512*h) (k+1)) boxCut ≤ masks)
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
    (hd : depth+2*width h J+15 ≤ lim.depth)
    (residual : ℤ) (μ₁ : ℕ → ℤ)
    (hresidual : residual = (subsetMask (querySet (k + 1) (outputRows w.2.2)) : ℤ))
    (hchildMasks : SegN μ₁ masks ((globalChildren ⟨k,hk⟩ (outputRows w.2.2 ⟨k,hk⟩) h).map subsetMask))
    (hchildL : SegN μ₁ dstL ((childPrefixes w.2.2 pre hk).map fun next =>
      subsetMask (leftPrefix (k+1) (prefixRows (J := J) next))))
    (hchildR : SegN μ₁ dstR ((childPrefixes w.2.2 pre hk).map fun next =>
      subsetMask (rightPrefix (k+1) (outputRows w.2.2) (prefixRows (J := J) next))))
    (hkeepChildren : Kept μ μ₁ masks)
    (hcRow : (outputRows w.2.2 ⟨k,hk⟩).card = 2*h) :
    Ends lim program depth
      (.call 45 [v 0,v 10,v 11,v 12,v 12,v 11,v 25,v 13,v 26,v 14,v 15,v 16,v 17,
    v 18,v 19,v 20,v 7,v 8,v 21,v 22,v 24,v 9,v 23] 0)
      ⟨frame (setLocal [width h J,h,rowMask (outputRows w.2.2) ⟨k,hk⟩,
        subsetMask (leftPrefix k (prefixRows (J := J) pre)),
        subsetMask (rightPrefix k (outputRows w.2.2) (prefixRows (J := J) pre)),
        subsetMask (querySet k (outputRows w.2.2)),masks,dstL,dstR,work,
        sourceCut h J,suffixStage J (512*h) (k+1),(k+1)*h,residualSize h J (k+1),
        t,baseL,baseR,boxCut,indexBase,ptrBase,count h (k+1),groupSize h,dst,selected,maskBase,(k+1)*(512*h)] 26 residual), μ₁⟩
      (LightBlockChildren.time (width h J) (2*h) h +
        LightReportingCatalogLevel.time h J (k+1) t (groupSize h) + 150 -
        ((List.map Expr.cost [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9]).sum + 2 +
        LightBlockChildren.time (J*(512*h)) (2*h) h))
      (fun σ' =>
        let counts := fun i => prefixQuery (rawOn h J pMod shift (A ×ˢ (B ×ˢ C)) a b c)
          w (k+1) (childAt w.2.2 pre hk i)
        σ'.loc 0 = ((LightReportingFilter.selected counts (groupSize h)).length : ℤ) ∧
        SegN σ'.mem selected (LightReportingFilter.selected counts (groupSize h)) ∧
        SegN σ'.mem dst (List.ofFn fun i : Fin (groupSize h) => counts i.val) ∧
        SegN σ'.mem masks ((globalChildren ⟨k,hk⟩ (outputRows w.2.2 ⟨k,hk⟩) h).map subsetMask) ∧
        SegN σ'.mem dstL ((childPrefixes w.2.2 pre hk).map fun next =>
          subsetMask (leftPrefix (k+1) (prefixRows (J := J) next))) ∧
        SegN σ'.mem dstR ((childPrefixes w.2.2 pre hk).map fun next =>
          subsetMask (rightPrefix (k+1) (outputRows w.2.2) (prefixRows (J := J) next))) ∧
        Kept μ σ'.mem masks) := by
  have hsourceL := LightSignedLeafBatch.storedThrough_of_on hstoredL
    (by intro i _ hi; exact hkeepChildren i (hi.trans_le hdataL))
  have hsourceR := LightSignedLeafBatch.storedThrough_of_on hstoredR
    (by intro i _ hi; exact hkeepChildren i (hi.trans_le hdataR))
  have hindexData' : ∃ S : List ℤ, Seg μ₁ indexBase S ∧
      S.Perm (ReportingHostPackedCatalog.codes (ReportingHostPackedCatalog.prefixKey h J (k+1)) (count h (k+1))) ∧
      S.Pairwise (· ≤ ·) := by
    obtain ⟨S,hseg,hperm,hsorted⟩ := hindexData
    have hlen := hperm.length_eq.trans (ReportingHostPackedCatalog.codes_length _ _)
    refine ⟨S,?_,hperm,hsorted⟩
    intro i hi
    exact (hkeepChildren _ (by rw [hlen] at hi; omega)).trans (hseg i hi)
  have hptrs' : SegN μ₁ ptrBase (List.ofFn fun i : Fin (count h (k+1)) =>
      boxBase+i.val*stride (suffixStage J (512*h) (k+1)) boxCut) := by
    intro i hi
    have hi' : i < count h (k+1) := by simpa only [List.length_map,List.length_ofFn] using hi
    exact (hkeepChildren _ (by omega)).trans (hptrs i hi)
  have hboxes' (i : ℕ) (hi : i < count h (k+1)) :=
    ReportingHostQueryBounds.boxStored_of_on (hboxes i hi) (by
      intro j _ hj
      exact hkeepChildren j (hj.trans_le (ReportingHostCatalogSelection.selected_box_end hi hboxesEnd)))
  have hreadL (i : ℕ) (hi : i < groupSize h) : μ₁ (dstL+i) =
      (subsetMask (leftPrefix (k+1) (prefixRows (J := J) (childAt w.2.2 pre hk i))) : ℤ) := by
    rw [childAt_eq_get w.2.2 pre hk i hi]
    have hs := hchildL.getElem (i := i) (by simpa only [List.length_map,childPrefixes_length] using hi)
    simpa only [List.getElem_map] using hs
  have hreadR (i : ℕ) (hi : i < groupSize h) : μ₁ (dstR+i) =
      (subsetMask (rightPrefix (k+1) (outputRows w.2.2)
        (prefixRows (J := J) (childAt w.2.2 pre hk i))) : ℤ) := by
    rw [childAt_eq_get w.2.2 pre hk i hi]
    have hs := hchildR.getElem (i := i) (by simpa only [List.length_map,childPrefixes_length] using hi)
    simpa only [List.getElem_map] using hs
  have hl := (ReportingHostRelocation.meets
    (LightReportingCatalogLevel.program_meets (depth := depth+1) (μ := μ₁) (k := k+1)
      (inL := dstL) (inR := dstR) (n := groupSize h) (dst := dst) (selected := selected)
      (maskBase := maskBase) (work := work)
      pMod shift A B C a b c w (childAt w.2.2 pre hk) (Nat.succ_le_of_lt hk)
      (childAt_valid w.2.2 pre hp hk) hkey hw (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) hright hdst hselected hqueryMasks hspace hpowSpace hemodSpace
      hword hlookupWord hvalueWord ht hboxCut hflags hsourceL hsourceR hindexData' hptrs' hboxes'
      hreadL hreadR (by omega)) LightBlockChildren.program).append [body 0 45]
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hl _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hl ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightBlockChildren.time, LightReportingCatalogLevel.time, hresidual, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightBlockChildren.time, LightReportingCatalogLevel.time, hresidual] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightBlockChildren.time, LightReportingCatalogLevel.time, hresidual] <;> omega)
      on_goal -1 => (rintro found μ₂ ⟨hfound,hselectedOut,hcounts,hkeepLevel⟩; try with_unfolding_none refine Ends.skip ?_))
  refine ⟨hfound,hselectedOut,hcounts,?_,?_,?_,?_⟩
  · intro i hi
    have hi' : i < groupSize h := by
      simpa only [List.length_map,globalChildren_length,hcRow,groupSize] using hi
    exact (hkeepLevel (masks+i) (by omega)).trans (hchildMasks i hi)
  · intro i hi
    have hi' : i < groupSize h := by simpa only [List.length_map,childPrefixes_length] using hi
    exact (hkeepLevel (dstL+i) (by omega)).trans (hchildL i hi)
  · intro i hi
    have hi' : i < groupSize h := by simpa only [List.length_map,childPrefixes_length] using hi
    exact (hkeepLevel (dstR+i) (by omega)).trans (hchildR i hi)
  · intro i hi
    exact (hkeepLevel i (by omega)).trans (hkeepChildren i hi)

end ThreeSum.LightReportingCatalogExpand
end


