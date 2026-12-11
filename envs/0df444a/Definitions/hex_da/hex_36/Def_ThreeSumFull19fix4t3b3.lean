-- Prove2me | Definitions.hex_da.hex_36.Def_ThreeSumFull19fix4t3b3
-- name    : ThreeSumFull19fix4t3b3
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T07:40:44.652101+00:00
-- url     : https://prove2.me/theorems/da36718b-7149-5271-97cf-7fdf46c95c66
-- title:
--   ThreeSumFull19fix4t3b3
-- statement:
--   ThreeSumFull19fix4t3b3 is a chunk in the ThreeSum development, successor of the published ThreeSumFull19fix4t3b2 chunk. It is the third finer-split stage of the repair of the giant LightReportingCatalogExpand program_meets argument at focus and have boundaries.

import Definitions.hex_fc.hex_39.Def_ThreeSumFull19fix4t3b2

import Mathlib

set_option autoImplicit false

section
/-! unit: Submission.ThreeSum.LightReportingCatalogExpand (stage 3 of 3: first call stage, assembly, time bound) -/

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

theorem program_meets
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
    (hd : depth+2*width h J+15 ≤ lim.depth) :
    Meets lim program 46 depth
      [width h J,h,rowMask (outputRows w.2.2) ⟨k,hk⟩,
        subsetMask (leftPrefix k (prefixRows (J := J) pre)),
        subsetMask (rightPrefix k (outputRows w.2.2) (prefixRows (J := J) pre)),
        subsetMask (querySet k (outputRows w.2.2)),masks,dstL,dstR,work,
        sourceCut h J,suffixStage J (512*h) (k+1),(k+1)*h,residualSize h J (k+1),
        t,baseL,baseR,boxCut,indexBase,ptrBase,count h (k+1),groupSize h,dst,selected,maskBase,(k+1)*(512*h)]
      μ (time h J k t)
      (fun r μ' =>
        let counts := fun i => prefixQuery (rawOn h J pMod shift (A ×ˢ (B ×ˢ C)) a b c)
          w (k+1) (childAt w.2.2 pre hk i)
        r = ((LightReportingFilter.selected counts (groupSize h)).length : ℤ) ∧
        SegN μ' selected (LightReportingFilter.selected counts (groupSize h)) ∧
        SegN μ' dst (List.ofFn fun i : Fin (groupSize h) => counts i.val) ∧
        SegN μ' masks ((globalChildren ⟨k,hk⟩ (outputRows w.2.2 ⟨k,hk⟩) h).map subsetMask) ∧
        SegN μ' dstL ((childPrefixes w.2.2 pre hk).map fun next =>
          subsetMask (leftPrefix (k+1) (prefixRows (J := J) next))) ∧
        SegN μ' dstR ((childPrefixes w.2.2 pre hk).map fun next =>
          subsetMask (rightPrefix (k+1) (outputRows w.2.2) (prefixRows (J := J) next))) ∧
        Kept μ μ' masks) := by
  have hchildWord : ((2^(width h J+1) : ℕ) : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr (Nat.le_mul_of_pos_left _ (by omega))).trans hword
  have hcRow : (outputRows w.2.2 ⟨k,hk⟩).card = 2*h :=
    LayerCounts.mem_vertices.mp (w.2.2 ⟨k,hk⟩).2.property
  have hc := ((LightBlockChildrenIndexed.program_meets (d := depth+1) (μ := μ)
    (masks := masks) (dstL := dstL) (dstR := dstR) (work := work)
    w.2.2 pre hp hk hw hmasks hleft (by omega) hpowSpace hchildWord
      (by change depth+1+width h J+3 ≤ lim.depth; omega)).append
      (LightReportingCatalogLevel.program.map
        (ReportingHostRelocation.relocate LightBlockChildren.program.length))).append [body 0 45]
  apply Meets.of_body (p := 46) (by rfl : program[46]? = some (body 0 45))
  unfold body time
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hc _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hc ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightBlockChildren.time, LightReportingCatalogLevel.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightBlockChildren.time, LightReportingCatalogLevel.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightBlockChildren.time, LightReportingCatalogLevel.time] <;> omega)
      on_goal -1 => (rintro residual μ₁ ⟨hresidual,hchildMasks,hchildL,hchildR,hkeepChildren⟩; try with_unfolding_none refine Ends.skip ?_))
  exact program_meets_stage2 pMod shift A B C a b c w pre hk hp hkey hw hdataL hdataR hindex hptr hboxesEnd hmasks hleft hright hdst hselected hqueryMasks hspace hpowSpace hemodSpace hword hlookupWord hvalueWord ht hboxCut hflags hstoredL hstoredR hindexData hptrs hboxes hd residual μ₁ hresidual hchildMasks hchildL hchildR hkeepChildren hcRow

theorem time_bound {h J k t : ℕ} (hk : k < J) (ht : t ≤ residualSize h J (k+1)+1) :
    time h J k t ≤
      25000*(width h J+1)^3*(LightSparseQuery.queryItems (residualSize h J (k+1)) t+1)*(groupSize h+1) := by
  have hc := LightBlockChildrenIndexed.time_bound (h := h) hk
  have hl := LightReportingCatalogLevel.time_bound (n := groupSize h) (Nat.succ_le_of_lt hk) ht
  have hp : (width h J+1)^2 ≤ (width h J+1)^3 := Nat.pow_le_pow_right (by omega) (by omega)
  have hm : (width h J+1)^2*(groupSize h+1) ≤
      (width h J+1)^3*(LightSparseQuery.queryItems (residualSize h J (k+1)) t+1)*(groupSize h+1) := by
    nlinarith [Nat.mul_le_mul_right (groupSize h+1) hp]
  have hpos : 1 ≤ (width h J+1)^3*(LightSparseQuery.queryItems (residualSize h J (k+1)) t+1)*(groupSize h+1) :=
    Nat.one_le_iff_ne_zero.mpr (by positivity)
  change LightBlockChildren.time (width h J) (2*h) h ≤ 1600*(width h J+1)^2*(groupSize h+1) at hc
  unfold time
  nlinarith


end ThreeSum.LightReportingCatalogExpand
end


