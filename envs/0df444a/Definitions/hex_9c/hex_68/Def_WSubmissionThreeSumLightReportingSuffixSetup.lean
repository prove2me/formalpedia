-- Prove2me | Definitions.hex_9c.hex_68.Def_WSubmissionThreeSumLightReportingSuffixSetup
-- name    : WSubmissionThreeSumLightReportingSuffixSetup
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T14:49:52.952676+00:00
-- url     : https://prove2.me/theorems/9c6897dc-5c59-5329-aa28-2f3481300770
-- title:
--   W module Submission.ThreeSum.LightReportingSuffixSetup
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_21.hex_95.Def_WSubmissionThreeSumLightReportingSuffixTable
import Definitions.hex_e5.hex_c1.Def_WSubmissionThreeSumApspLangLibCopy
import Definitions.hex_8d.hex_b2.Def_WSubmissionThreeSumApspLangLibSeg
import Definitions.hex_f8.hex_c3.Def_WSubmissionThreeSumLightPascal
import Definitions.hex_53.hex_1b.Def_WSubmissionThreeSumLightSubsetAddress
import Definitions.hex_d9.hex_25.Def_WSubmissionThreeSumSubsetAddress
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/-!
# Complete suffix-local box preprocessing, including its own shift factor

The program constructs the mask-lifting power, fills every local compact leaf
through the original global source reads, and builds every local prefix-zeta
stage. Its exponentially sized domain is the residual width V.
-/

namespace ThreeSum.LightReportingSuffixSetup

open Light ThreeSum.SubsetAddress ThreeSum.LightPascal ThreeSum.LightSubsetAddress
open ReportingHostSuffix

variable {lim : Limits}

def coreBody (pTable pStages : ℕ) : Stmt :=
  .call pTable [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10,v 11,v 12,v 13,v 14] 15 ;;
  .call pStages [v 8,v 2,v 12,v 13,v 14] 0

def body (pPowers pCore : ℕ) : Stmt :=
  .call pPowers [v 14,v 9 +' k 1,k 2] 15 ;;
  .set 16 (M (v 14 +' v 9)) ;;
  .call pCore [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 16,v 10,v 11,v 12,v 13,v 14] 0

def program : Program := LightReportingSuffixTable.program ++ [coreBody 27 2,body 14 28]

def procs : LightSignedLeafCell.Procs program 6 10 where
  pUnion := 7
  pLookup := 8
  pSign := 19
  pSize := 9
  pSetup := 11
  pBuild := 12
  pFill := 13
  pRow := 15
  pLinear := 24
  pPowers := 14
  pRank := 16
  pOffset := 17
  pErase := 18
  leaf := rfl
  union := rfl
  lookup := rfl
  sign := rfl
  size := rfl
  address := rfl
  setup := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  offset := rfl
  erase := rfl

def coreTime (W V cut : ℕ) : ℕ := LightReportingSuffixTable.time W V cut+LightBoxStages.time V cut+70
def time (W V cut offset : ℕ) : ℕ := powTableTime (offset+1)+coreTime W V cut+100

theorem core_meets {μ : ℕ → ℤ} {W V offset sourceCut boxCut stage baseL baseR boxBase maskBase work B D d : ℕ}
    (hfit : offset+V ≤ W) (preL preR : Finset (Fin W)) (f g : Finset (Fin W) → ℤ)
    (hw : (lim.space : ℤ) ≤ lim.word) (hcut : sourceCut ≤ W) (hboxCut : boxCut ≤ V)
    (hstage : stage ≤ W)
    (hdataL : baseL+(W+1)*downsetCap W sourceCut ≤ boxBase)
    (hdataR : baseR+(W+1)*downsetCap W sourceCut ≤ boxBase)
    (hbox : boxBase+(V+1)*downsetCap V boxCut ≤ maskBase)
    (hmasks : maskBase+downsetCap V boxCut ≤ work)
    (hspace : work+1+tableSize W+(W+1) ≤ lim.space)
    (hword : (((W+1)*2^(W+1) : ℕ) : ℤ) ≤ lim.word)
    (hvalueWord : ((2^V*((2^stage*B)*(2^stage*D)) : ℕ) : ℤ) ≤ lim.word)
    (hpreL : preL.card+boxCut ≤ sourceCut) (hpreR : preR.card+boxCut ≤ sourceCut)
    (hf : ∀ T, T.card ≤ sourceCut → |f T| ≤ B)
    (hg : ∀ T, T.card ≤ sourceCut → |g T| ≤ D)
    (hstoredL : LightZetaStages.StoredThrough μ baseL sourceCut f W)
    (hstoredR : LightZetaStages.StoredThrough μ baseR sourceCut g W)
    (hd : d+W+10 ≤ lim.depth) :
    Meets lim program 28 d
      [W,sourceCut,boxCut,stage,preL.card,subsetMask preL,preR.card,subsetMask preR,
        V,2^offset,baseL,baseR,boxBase,maskBase,work] μ (coreTime W V boxCut)
      (fun _ μ' =>
        LightBoxStages.StoredThrough μ' boxBase boxCut (leafWeight hfit f g stage preL preR) V ∧
        LightZetaStages.StoredThrough μ' baseL sourceCut f W ∧
        LightZetaStages.StoredThrough μ' baseR sourceCut g W ∧
        KeptBut μ μ' maskBase boxBase ((V+1)*downsetCap V boxCut)) := by
  have hV : V ≤ W := by omega
  have hcap : downsetCap V boxCut ≤ (V+1)*downsetCap V boxCut :=
    Nat.le_mul_of_pos_left _ (by omega)
  have hproductWord : (((2^stage*B)*(2^stage*D) : ℕ) : ℤ) ≤ lim.word := by
    have hh : (2^stage*B)*(2^stage*D) ≤ 2^V*((2^stage*B)*(2^stage*D)) :=
      Nat.le_mul_of_pos_left _ (by positivity)
    exact (by exact_mod_cast hh : (((2^stage*B)*(2^stage*D) : ℕ) : ℤ) ≤
      ((2^V*((2^stage*B)*(2^stage*D)) : ℕ) : ℤ)).trans hvalueWord
  have hleafBound : ∀ S, S.card ≤ boxCut →
      |leafWeight hfit f g stage preL preR S| ≤ (((2^stage*B)*(2^stage*D) : ℕ) : ℤ) := by
    intro S hS
    apply leafWeight_abs_le (sourceCut := sourceCut) hfit f g preL preR S hstage
    · have he := Finset.card_union_le preL (liftSet hfit S)
      rw [liftSet_card] at he
      exact he.trans ((Nat.add_le_add_left hS _).trans hpreL)
    · have he := Finset.card_union_le preR (liftSet hfit S)
      rw [liftSet_card] at he
      exact he.trans ((Nat.add_le_add_left hS _).trans hpreR)
    · exact hf
    · exact hg
  apply Meets.of_body (p := 28) (by rfl : program[28]? = some (coreBody 27 2))
  unfold coreBody coreTime
  have hl := LightReportingSuffixTable.meets (P := program) (pMain := 27)
    (pEnumSetup := 3) (pEnum := 20) (pBatch := 26) (pCell := 25) (d := d+1) (μ := μ)
    rfl procs rfl rfl rfl rfl hfit preL preR f g hw hcut hboxCut hstage
    (by omega) (by omega) (by omega) hmasks (Or.inl hdataL) (Or.inl hdataR)
    hspace hword hproductWord hpreL hpreR hf hg hstoredL hstoredR (by omega)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (hl _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (hl) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightReportingSuffixTable.time,LightBoxStages.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [LightReportingSuffixTable.time,LightBoxStages.time] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, LightReportingSuffixTable.time,LightBoxStages.time] <;> omega)
    on_goal -1 => (rintro leafRet μ₁ ⟨hleaves,hkeepLeaf⟩ <;> try with_unfolding_none refine Ends.skip ?_))
  have hb := LightBoxStages.meets (P := program) (pMain := 2) (pSize := 9) (pPass := 21)
    (pEnumSetup := 3) (pEnum := 20) (pBatch := 22) (pCell := 23) (d := d+1) (μ := μ₁)
    rfl procs.size rfl rfl rfl rfl rfl procs.setup procs.offset procs.erase
    (leafWeight hfit f g stage preL preR) hw hboxCut hbox hmasks
    (LightReportingSuffixCell.small_space hV hspace) (LightReportingSuffixCell.small_word hV hword)
    hvalueWord hleaves hleafBound (by omega)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (hb _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (hb) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightReportingSuffixTable.time,LightBoxStages.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [LightReportingSuffixTable.time,LightBoxStages.time] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, LightReportingSuffixTable.time,LightBoxStages.time] <;> omega)
    on_goal -1 => (rintro boxRet μ₂ ⟨hboxes,hkeepBox⟩ <;> try with_unfolding_none refine Ends.skip ?_))
  have hkept : KeptBut μ μ₂ maskBase boxBase ((V+1)*downsetCap V boxCut) := by
    intro i hi
    exact (hkeepBox i hi).trans (hkeepLeaf i ⟨hi.1,by omega⟩)
  refine ⟨hboxes,?_,?_,hkept⟩
  · apply LightSignedLeafBatch.storedThrough_of_on hstoredL
    intro i hi₀ hi₁
    exact hkept i ⟨by omega,Or.inl (by omega)⟩
  · apply LightSignedLeafBatch.storedThrough_of_on hstoredR
    intro i hi₀ hi₁
    exact hkept i ⟨by omega,Or.inl (by omega)⟩

theorem program_meets {μ : ℕ → ℤ} {W V offset sourceCut boxCut stage baseL baseR boxBase maskBase work B D d : ℕ}
    (hfit : offset+V ≤ W) (preL preR : Finset (Fin W)) (f g : Finset (Fin W) → ℤ)
    (hw : (lim.space : ℤ) ≤ lim.word) (hcut : sourceCut ≤ W) (hboxCut : boxCut ≤ V)
    (hstage : stage ≤ W)
    (hdataL : baseL+(W+1)*downsetCap W sourceCut ≤ boxBase)
    (hdataR : baseR+(W+1)*downsetCap W sourceCut ≤ boxBase)
    (hbox : boxBase+(V+1)*downsetCap V boxCut ≤ maskBase)
    (hmasks : maskBase+downsetCap V boxCut ≤ work)
    (hspace : work+1+tableSize W+(W+1) ≤ lim.space)
    (hword : (((W+1)*2^(W+1) : ℕ) : ℤ) ≤ lim.word)
    (hvalueWord : ((2^V*((2^stage*B)*(2^stage*D)) : ℕ) : ℤ) ≤ lim.word)
    (hpreL : preL.card+boxCut ≤ sourceCut) (hpreR : preR.card+boxCut ≤ sourceCut)
    (hf : ∀ T, T.card ≤ sourceCut → |f T| ≤ B)
    (hg : ∀ T, T.card ≤ sourceCut → |g T| ≤ D)
    (hstoredL : LightZetaStages.StoredThrough μ baseL sourceCut f W)
    (hstoredR : LightZetaStages.StoredThrough μ baseR sourceCut g W)
    (hd : d+W+11 ≤ lim.depth) :
    Meets lim program 29 d
      [W,sourceCut,boxCut,stage,preL.card,subsetMask preL,preR.card,subsetMask preR,
        V,offset,baseL,baseR,boxBase,maskBase,work] μ (time W V boxCut offset)
      (fun _ μ' =>
        LightBoxStages.StoredThrough μ' boxBase boxCut (leafWeight hfit f g stage preL preR) V ∧
        LightZetaStages.StoredThrough μ' baseL sourceCut f W ∧
        LightZetaStages.StoredThrough μ' baseR sourceCut g W ∧
        KeptBut μ μ' maskBase boxBase ((V+1)*downsetCap V boxCut)) := by
  have hpowWord (j : ℕ) (hj : j ≤ offset+1) : ((2^j : ℕ) : ℤ) ≤ lim.word := by
    have hm : 2^j ≤ (W+1)*2^(W+1) :=
      (Nat.pow_le_pow_right (by decide : 1 ≤ (2 : ℕ)) (by omega)).trans
        (Nat.le_mul_of_pos_left _ (by omega))
    exact (by exact_mod_cast hm : ((2^j : ℕ) : ℤ) ≤
      (((W+1)*2^(W+1) : ℕ) : ℤ)).trans hword
  apply Meets.of_body (p := 29) (by rfl : program[29]? = some (body 14 28))
  unfold body time
  have hp := powTable_meets (P := program) (p := 14) (d := d+1) (μ := μ)
    (dst := work) (L := offset+1) (b := 2) rfl hw (by omega) hpowWord
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (hp _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (hp) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, powTableTime,coreTime] <;> first | omega | (ring_nf; omega)) | omega | (simp [powTableTime,coreTime] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, powTableTime,coreTime] <;> omega)
    on_goal -1 => (rintro powRet μ₁ ⟨hpowers,hkeepPowers⟩ <;> try with_unfolding_none refine Ends.skip ?_))
  have hpower := powers_of_segment hpowers
  have hread : μ₁ (work+offset) = ((2^offset : ℕ) : ℤ) := hpower offset le_rfl
  have hreadInt : μ₁ (work+offset) = (2 : ℤ)^offset := by simpa using hread
  have hpWord := hpowWord offset (by omega)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (2^offset : ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hread,hreadInt,powTableTime,coreTime] <;> first | omega | (ring_nf; omega)) | omega | (simp [hread,hreadInt,powTableTime,coreTime] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, hread,hreadInt,powTableTime,coreTime] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  have hstoredL₁ := LightSignedLeafBatch.storedThrough_of_on hstoredL
    (by intro i _ hi; exact hkeepPowers i (Or.inl (by omega)))
  have hstoredR₁ := LightSignedLeafBatch.storedThrough_of_on hstoredR
    (by intro i _ hi; exact hkeepPowers i (Or.inl (by omega)))
  have hcore := core_meets (d := d+1) (μ := μ₁) hfit preL preR f g hw hcut hboxCut hstage
    hdataL hdataR hbox hmasks hspace hword hvalueWord hpreL hpreR hf hg hstoredL₁ hstoredR₁ (by omega)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (hcore _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (hcore) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, powTableTime,coreTime] <;> first | omega | (ring_nf; omega)) | omega | (simp [powTableTime,coreTime] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, powTableTime,coreTime] <;> omega)
    on_goal -1 => (rintro res μ₂ ⟨hboxes,hL,hR,hkeepCore⟩ <;> try with_unfolding_none refine Ends.skip ?_))
  refine ⟨hboxes,hL,hR,?_⟩
  intro i hi
  exact (hkeepCore i hi).trans (hkeepPowers i (Or.inl (by omega)))

theorem coreTime_bound {W V cut : ℕ} (hV : V ≤ W) (hcut : cut ≤ V) :
    coreTime W V cut ≤ 19000*(W+1)^4*(downsetCap V cut+1) := by
  have hl := LightReportingSuffixTable.time_bound hV hcut
  have hb := LightBoxStages.time_bound hcut
  have hp : (W+1)^3 ≤ (W+1)^4 := Nat.pow_le_pow_right (by omega) (by omega)
  have hv := Nat.pow_le_pow_left (Nat.succ_le_succ hV) 4
  have hm := Nat.mul_le_mul_right (downsetCap V cut+1) (Nat.mul_le_mul_left 12000 hp)
  have hn := Nat.mul_le_mul_right (downsetCap V cut+1) (Nat.mul_le_mul_left 6000 hv)
  have hpos : 1 ≤ (W+1)^4*(downsetCap V cut+1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  unfold coreTime
  nlinarith

theorem time_bound {W V cut offset : ℕ} (hfit : offset+V ≤ W) (hcut : cut ≤ V) :
    time W V cut offset ≤ 20000*(W+1)^4*(downsetCap V cut+1) := by
  have hc := coreTime_bound (by omega : V ≤ W) hcut
  have hp : W+1 ≤ (W+1)^4 := by
    simpa using (Nat.pow_le_pow_right (by omega : 1 ≤ W+1) (by decide : 1 ≤ 4))
  have hm := Nat.le_mul_of_pos_right ((W+1)^4) (by omega : 0 < downsetCap V cut+1)
  unfold time powTableTime
  nlinarith

end ThreeSum.LightReportingSuffixSetup
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


