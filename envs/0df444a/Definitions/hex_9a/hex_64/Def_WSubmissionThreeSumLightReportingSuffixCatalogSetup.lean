-- Prove2me | Definitions.hex_9a.hex_64.Def_WSubmissionThreeSumLightReportingSuffixCatalogSetup
-- name    : WSubmissionThreeSumLightReportingSuffixCatalogSetup
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T15:00:28.935432+00:00
-- url     : https://prove2.me/theorems/9a6493f3-2f1b-5a91-8cde-336373264664
-- title:
--   W module Submission.ThreeSum.LightReportingSuffixCatalogSetup
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_33.hex_76.Def_WSubmissionThreeSumLightReportingSuffixCatalog
import Definitions.hex_e5.hex_c1.Def_WSubmissionThreeSumApspLangLibCopy
import Definitions.hex_8d.hex_b2.Def_WSubmissionThreeSumApspLangLibSeg
import Definitions.hex_f8.hex_c3.Def_WSubmissionThreeSumLightPascal
import Definitions.hex_53.hex_1b.Def_WSubmissionThreeSumLightSubsetAddress
import Definitions.hex_d9.hex_25.Def_WSubmissionThreeSumSubsetAddress
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/-! # Suffix catalog construction computes its own physical table stride -/

namespace ThreeSum.LightReportingSuffixCatalogSetup

open Light ThreeSum.SubsetAddress ThreeSum.LightPascal ThreeSum.LightSubsetAddress
open ReportingHostSuffix LightReportingSuffixCatalog

variable {lim : Limits}

def body (pSize pCatalog : ℕ) : Stmt :=
  .call pSize [v 6,v 2,v 16] 17 ;;
  .set 18 ((v 6 +' k 1) *' v 17) ;;
  .call pCatalog [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10,v 11,v 12,
    v 13,v 14,v 18,v 15,v 16] 0

def program : Program := LightReportingSuffixCatalog.program ++ [body 9 30]

def time (W V cut offset n : ℕ) : ℕ :=
  LightDownsetSize.time V+LightReportingSuffixCatalog.time W V cut offset n+100

theorem program_meets
    {μ : ℕ → ℤ} {W V offset cut boxCut stage cL cR baseL baseR inL inR n ptrBase boxBase maskBase work B D d : ℕ}
    (hfit : offset+V ≤ W) (preL preR : ℕ → Finset (Fin W)) (f g : Finset (Fin W) → ℤ)
    (hw : (lim.space : ℤ) ≤ lim.word) (hcut : cut ≤ W) (hboxCut : boxCut ≤ V) (hstage : stage ≤ W)
    (hn : 0 < n)
    (hdataL : baseL+(W+1)*downsetCap W cut ≤ ptrBase)
    (hdataR : baseR+(W+1)*downsetCap W cut ≤ ptrBase)
    (hinL : inL+n ≤ ptrBase) (hinR : inR+n ≤ ptrBase)
    (hptr : ptrBase+n ≤ boxBase) (hbox : boxBase+n*stride V boxCut ≤ maskBase)
    (hmasks : maskBase+downsetCap V boxCut ≤ work)
    (hspace : work+1+tableSize W+(W+1) ≤ lim.space)
    (hword : (((W+1)*2^(W+1) : ℕ) : ℤ) ≤ lim.word)
    (hvalueWord : ((2^V*((2^stage*B)*(2^stage*D)) : ℕ) : ℤ) ≤ lim.word)
    (hcardL : ∀ i < n, (preL i).card = cL) (hcardR : ∀ i < n, (preR i).card = cR)
    (hpreL : cL+boxCut ≤ cut) (hpreR : cR+boxCut ≤ cut)
    (hf : ∀ S, S.card ≤ cut → |f S| ≤ B) (hg : ∀ S, S.card ≤ cut → |g S| ≤ D)
    (hstoredL : LightZetaStages.StoredThrough μ baseL cut f W)
    (hstoredR : LightZetaStages.StoredThrough μ baseR cut g W)
    (hreadL : ∀ i < n, μ (inL+i) = (subsetMask (preL i) : ℤ))
    (hreadR : ∀ i < n, μ (inR+i) = (subsetMask (preR i) : ℤ))
    (hd : d+W+13 ≤ lim.depth) :
    Meets lim program 31 d
      [W,cut,boxCut,stage,cL,cR,V,offset,baseL,baseR,inL,inR,n,ptrBase,boxBase,maskBase,work]
      μ (time W V boxCut offset n)
      (fun _ μ' =>
        SegN μ' ptrBase (List.ofFn fun i : Fin n => boxBase+i.val*stride V boxCut) ∧
        (∀ i < n, LightBoxStages.StoredThrough μ' (boxBase+i*stride V boxCut) boxCut
          (leafWeight hfit f g stage (preL i) (preR i)) V) ∧
        LightZetaStages.StoredThrough μ' baseL cut f W ∧
        LightZetaStages.StoredThrough μ' baseR cut g W ∧
        Kept μ μ' ptrBase) := by
  have hV : V ≤ W := by omega
  have hstride : stride V boxCut ≤ lim.space :=
    (Nat.le_mul_of_pos_left _ hn).trans (by omega)
  have hstrideWord : (((V+1)*downsetCap V boxCut : ℕ) : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr hstride).trans hw
  have hstrideWordZ : ((V : ℤ)+1)*(downsetCap V boxCut : ℤ) ≤ lim.word := by
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_one] using hstrideWord
  have hstrideNonneg : 0 ≤ ((V : ℤ)+1)*(downsetCap V boxCut : ℤ) := by positivity
  apply Meets.of_body (p := 31) (by rfl : program[31]? = some (body 9 30))
  unfold body time
  have hc := (LightDownsetSize.meets (P := LightReportingSuffixSetup.program) (pMain := 9)
    (d := d+1) (μ := μ) (L := V) (cut := boxCut) (work := work)
    LightReportingSuffixSetup.procs.size LightReportingSuffixSetup.procs.setup
    LightReportingSuffixSetup.procs.offset hw
    (LightReportingSuffixCell.small_space hV hspace)
    (LightReportingSuffixCell.small_word hV hword) hboxCut (by omega)).append
      [LightReportingSuffixCatalog.body 29,body 9 30]
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (hc _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (hc) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightDownsetSize.time,LightReportingSuffixCatalog.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [LightDownsetSize.time,LightReportingSuffixCatalog.time] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, LightDownsetSize.time,LightReportingSuffixCatalog.time] <;> omega)
    on_goal -1 => (rintro sizeRet μ₁ ⟨hsize,hkeepSize⟩ <;> try with_unfolding_none refine Ends.skip ?_))
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (stride V boxCut : ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hsize,stride,hstrideWord,hstrideWordZ,hstrideNonneg, LightDownsetSize.time,LightReportingSuffixCatalog.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [hsize,stride,hstrideWord,hstrideWordZ,hstrideNonneg, LightDownsetSize.time,LightReportingSuffixCatalog.time] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, hsize,stride,hstrideWord,hstrideWordZ,hstrideNonneg, LightDownsetSize.time,LightReportingSuffixCatalog.time] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  have hstoredL₁ := LightSignedLeafBatch.storedThrough_of_on hstoredL
    (by intro i _ hi; exact hkeepSize i (by omega))
  have hstoredR₁ := LightSignedLeafBatch.storedThrough_of_on hstoredR
    (by intro i _ hi; exact hkeepSize i (by omega))
  have hreadL₁ : ∀ i < n, μ₁ (inL+i) = (subsetMask (preL i) : ℤ) := by
    intro i hi
    exact (hkeepSize _ (by omega)).trans (hreadL i hi)
  have hreadR₁ : ∀ i < n, μ₁ (inR+i) = (subsetMask (preR i) : ℤ) := by
    intro i hi
    exact (hkeepSize _ (by omega)).trans (hreadR i hi)
  have hcat := (LightReportingSuffixCatalog.program_meets (d := d+1) (μ := μ₁)
    hfit preL preR f g hw hcut hboxCut hstage hdataL hdataR hinL hinR hptr hbox hmasks
    hspace hword hvalueWord hcardL hcardR hpreL hpreR hf hg hstoredL₁ hstoredR₁ hreadL₁ hreadR₁
    (by omega)).append [body 9 30]
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (hcat _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (hcat) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightDownsetSize.time,LightReportingSuffixCatalog.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [LightDownsetSize.time,LightReportingSuffixCatalog.time] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, LightDownsetSize.time,LightReportingSuffixCatalog.time] <;> omega)
    on_goal -1 => (rintro result μ₂ ⟨hptrs,hboxes,hL,hR,hkeepCat⟩ <;> try with_unfolding_none refine Ends.skip ?_))
  refine ⟨hptrs,hboxes,hL,hR,?_⟩
  intro i hi
  exact (hkeepCat i hi).trans (hkeepSize i (by omega))

theorem time_bound {W V cut offset n : ℕ} (hfit : offset+V ≤ W) (hcut : cut ≤ V) :
    time W V cut offset n ≤ 23000*(W+1)^4*(downsetCap V cut+1)*(n+1) := by
  have hc := LightReportingSuffixCatalog.time_bound (n := n) hfit hcut
  have hs := LightDownsetSize.time_bound V
  have hV : V ≤ W := by omega
  have hp : (V+1)^2 ≤ (W+1)^4 :=
    (Nat.pow_le_pow_left (Nat.succ_le_succ hV) 2).trans
      (Nat.pow_le_pow_right (by omega) (by decide))
  have hpos : 1 ≤ (W+1)^4*(downsetCap V cut+1)*(n+1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hm : (W+1)^4 ≤ (W+1)^4*(downsetCap V cut+1)*(n+1) :=
    (Nat.le_mul_of_pos_right _ (by omega)).trans (Nat.le_mul_of_pos_right _ (by omega))
  unfold time
  nlinarith

end ThreeSum.LightReportingSuffixCatalogSetup
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


