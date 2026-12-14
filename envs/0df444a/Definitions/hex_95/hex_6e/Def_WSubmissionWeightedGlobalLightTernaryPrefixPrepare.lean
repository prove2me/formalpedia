-- Prove2me | Definitions.hex_95.hex_6e.Def_WSubmissionWeightedGlobalLightTernaryPrefixPrepare
-- name    : WSubmissionWeightedGlobalLightTernaryPrefixPrepare
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T19:58:22.898819+00:00
-- url     : https://prove2.me/theorems/956e31c9-59a2-5eaf-a562-ca0899479cc1
-- title:
--   W module Submission.Weighted.Global.LightTernaryPrefixPrepare
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_1e.hex_ae.Def_WSubmissionWeightedGlobalBank
import Definitions.hex_b8.hex_78.Def_WSubmissionWeightedGlobalTernaryPrefixHeaderSegment
import Definitions.hex_14.hex_9c.Def_WSubmissionWeightedGlobalTernaryPrefixSetupResources
import Definitions.hex_6a.hex_7b.Def_WSubmissionThreeSumApspLangRegions
import Definitions.hex_ba.hex_ac.Def_WSubmissionThreeSumApspLangTactics
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
/-
Adapted from proof-factory/3sum-bound, commit
8af82141280754b0c46d3dacb926426265da6f99. Apache-2.0.
Global caller migration for weighted caches and the new rational type.
This source is a proof obligation until it has passed Lean checking.
-/

noncomputable section
namespace ThreeSum.LightWeightedGlobalPrefixPrepare
open Light LightWeightedGlobalPrefixLoop
set_option maxHeartbeats 8000000
set_option maxRecDepth 24000

def seedChanged (μ : ℕ→ℤ) (seed power header s : ℕ) : ℕ→ℤ :=
  Function.update (Function.update (Function.update (Function.update μ (seed+4) power)
    (seed+6) power) (seed+24) header) (seed+39) s

def time (m j alpha2 : ℕ) : ℕ :=
  LightWeightedGlobalPrefixSetup.allocateTime m (j+1)+LightWeightedGlobalPrefixHeader.time (j+1) alpha2+1250

def headerLoc (m F p template liveHeader prefixFree alpha2 alphaRank localQ radix J j power Fbase Gbase : ℕ)
    (ret : ℤ) : ℕ→ℤ :=
  frame (LightWeightedGlobalPrefixHeader.args template liveHeader
    (LightWeightedGlobalPrefixSetup.headerAt prefixFree m (j+1)) (j+1) m p power alpha2 alphaRank localQ radix J++
    LightWeightedGlobalPrefixHeader.locals (LightWeightedGlobalPrefixSetup.N m (j+1))
      (LightWeightedGlobalPrefixSetup.T m (j+1)) (2*LightWeightedGlobalPrefixSetup.N m (j+1))
      (F^(j+1)) (LightWeightedGlobalPrefixSetup.nb m (j+1)) prefixFree
      (LightWeightedGlobalPrefixSetup.workAt prefixFree m (j+1)) (j+1) p power alpha2 alphaRank localQ radix Fbase Gbase++[ret])

def HeaderReceipt (μ ν : ℕ→ℤ)
    (m F p template liveHeader prefixFree alpha2 alphaRank localQ radix J j power Fbase Gbase : ℕ) : Prop :=
  ∃ μcopy ret, (∀i<106, μcopy (liveHeader+i)=μ (template+i)) ∧ SameOutside μ μcopy liveHeader 106 ∧
    ν=Function.update (LightWeightedGlobalPrefixHeader.patch liveHeader
      (headerLoc m F p template liveHeader prefixFree alpha2 alphaRank localQ radix J j power Fbase Gbase ret)
      μcopy headerWrites) (liveHeader+104) 0

/-- This is a genuine execution certificate for the preparation prefix of
entry180: all bank enumeration, header construction, and budget arithmetic
execute. The inputs contain ordinary memory and arithmetic guards only. -/
theorem meets {lim : Limits} {P : Program}
    {main m F p liveSeed template liveHeader prefixFree alpha2 alphaRank localQ radix J a b scale j power
      Fbase Gbase xB xC xP tB tC tP d : ℕ}
    (hmain : P[main]?=some prepareBody)
    (hpAllocate : P[184]?=some (LightWeightedGlobalPrefixSetup.allocateBody 180 179))
    (hpPrefix : P[179]?=some (LightWeightedGlobalPrefixSetup.body 180 181))
    (hpPower : P[180]?=some LightNatPower.body)
    (hpSetup : P[181]?=some (LightWeightedEnumerationSetup.body 182 183))
    (hpPowers : P[182]?=some powTableBody)
    (hpEnum : P[183]?=some (LightCacheEnumeration.body 183))
    (hpHeader : P[191]?=some headerBody) (hpCopy : P[189]?=some copyBody)
    (hpRepeat : P[190]?=some LightTernaryRepeatWord.body)
    (hpBudget : P[195]?=some LightTernaryBudgetStep.body)
    (μ : ℕ→ℤ) (hw : (lim.space:ℤ)≤lim.word)
    (hprefixSpace : LightWeightedGlobalPrefixSetup.endAt prefixFree m (j+1)≤lim.space)
    (hprefixWord : (LightWeightedGlobalPrefixSetup.word m (j+1) F:ℤ)≤lim.word)
    (hdepth : d+LightWeightedGlobalPrefixSetup.N m (j+1)+5≤lim.depth)
    (hj : ((j+1:ℕ):ℤ)≤lim.word)
    (htemplate : template+106≤liveHeader) (hheader : liveHeader+106≤liveSeed)
    (hseed : liveSeed+48≤prefixFree)
    (hF : μ (template+99)=(Fbase:ℤ)) (hG : μ (template+100)=(Gbase:ℤ))
    (hD : LightWeightedGlobalPrefixSetup.T m (j+1)+3413539902549447179746663≤(3411048638174217874777508*(alphaRank*(j+1))+7473793125687914907468*(alpha2*(j+1))))
    (hN1 : (LightWeightedGlobalPrefixSetup.N m (j+1):ℤ)+1≤lim.word)
    (hfits : ∀x∈(LightWeightedGlobalPrefixHeader.args template liveHeader
      (LightWeightedGlobalPrefixSetup.headerAt prefixFree m (j+1)) (j+1) m p power alpha2 alphaRank localQ radix J++
      LightWeightedGlobalPrefixHeader.locals (LightWeightedGlobalPrefixSetup.N m (j+1))
        (LightWeightedGlobalPrefixSetup.T m (j+1)) (2*LightWeightedGlobalPrefixSetup.N m (j+1))
        (F^(j+1)) (LightWeightedGlobalPrefixSetup.nb m (j+1)) prefixFree
        (LightWeightedGlobalPrefixSetup.workAt prefixFree m (j+1)) (j+1) p power alpha2 alphaRank localQ radix Fbase Gbase),
      |x|≤lim.word)
    (hpower : ∀i≤alpha2*(j+1), ((2^i:ℕ):ℤ)≤lim.word)
    (hquery : ∀i≤j+1, (LightTernaryRepeatWord.value localQ radix i:ℤ)≤lim.word)
    (hbudget : Seg μ (liveSeed+41) (LightTernaryBudgetStep.oldValues xB xC xP tB tC tP))
    (hnext : ∀x∈LightTernaryBudgetStep.nextValues p a b scale xB xC xP tB tC tP, x≤lim.word)
    (hmid : ((tP*b:ℕ):ℤ)≤lim.word) (h9 : (9:ℤ)≤lim.word) :
    Meets lim P main d (stepArgs m F p liveSeed template liveHeader prefixFree alpha2 alphaRank localQ radix J a b scale j power)
      μ (time m j alpha2)
      (fun r ν=>r=((power*p:ℕ):ℤ) ∧ ∃ μ₁ μ₂,
        Seg μ₁ (LightWeightedGlobalPrefixSetup.headerAt prefixFree m (j+1))
          (LightWeightedGlobalPrefixSetup.header m (j+1) F prefixFree (LightWeightedGlobalPrefixSetup.workAt prefixFree m (j+1))) ∧
        Seg μ₁ prefixFree ((WeightedAddresses.codes (LightWeightedGlobalPrefixSetup.N m (j+1))
          (LightWeightedGlobalPrefixSetup.T m (j+1))).map (fun (c:ℕ)=>(c:ℤ))) ∧
        LightSubsetAddress.Powers μ₁ (LightWeightedGlobalPrefixSetup.workAt prefixFree m (j+1))
          (2*LightWeightedGlobalPrefixSetup.N m (j+1)) ∧ Kept μ μ₁ prefixFree ∧
        HeaderReceipt μ₁ μ₂ m F p template liveHeader prefixFree alpha2 alphaRank localQ radix J j power Fbase Gbase ∧
        SameOutside μ₁ μ₂ liveHeader 106 ∧
        ν=LightTernaryBudgetStep.changed (seedChanged μ₂ liveSeed power liveHeader (j+1))
          (liveSeed+41) p a b scale xB xC xP tB tC tP) :=by
  have hprefixEnd : prefixFree≤lim.space :=by
    have hh:=hprefixSpace
    unfold LightWeightedGlobalPrefixSetup.endAt LightWeightedGlobalPrefixSetup.headerAt LightWeightedGlobalPrefixSetup.workAt at hh
    generalize 4^(LightWeightedGlobalPrefixSetup.N m (j+1))=mask at hh
    omega
  have hseedWord : (liveSeed:ℤ)+48≤lim.word :=(by exact_mod_cast (show liveSeed+48≤lim.space by omega) : (liveSeed:ℤ)+48≤(lim.space:ℤ)).trans hw
  have hpowerWord : (power:ℤ)≤lim.word :=by
    have hh:=hfits (power:ℤ) (by simp [LightWeightedGlobalPrefixHeader.args])
    exact (le_abs_self _).trans hh
  have hd : d<lim.depth :=by omega
  have hcPrefix:=LightWeightedGlobalPrefixSetup.allocate_meets (d:=d+1)
    hpAllocate hpPower hpPrefix hpSetup hpPowers hpEnum μ hw hprefixSpace hprefixWord (by omega)
  apply Meets.of_body hmain
  unfold prepareBody time
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (j+1:ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, stepArgs,LightWeightedGlobalPrefixSetup.allocateTime,LightWeightedGlobalPrefixHeader.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [stepArgs,LightWeightedGlobalPrefixSetup.allocateTime,LightWeightedGlobalPrefixHeader.time] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, stepArgs,LightWeightedGlobalPrefixSetup.allocateTime,LightWeightedGlobalPrefixHeader.time] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (hcPrefix _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (hcPrefix) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, stepArgs,LightWeightedGlobalPrefixSetup.allocateTime,LightWeightedGlobalPrefixHeader.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [stepArgs,LightWeightedGlobalPrefixSetup.allocateTime,LightWeightedGlobalPrefixHeader.time] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, stepArgs,LightWeightedGlobalPrefixSetup.allocateTime,LightWeightedGlobalPrefixHeader.time] <;> omega)
    on_goal -1 => (rintro hdr μ₁ ⟨hHdr,hHeader,hCodes,hPowers,hKeep⟩ <;> try with_unfolding_none refine Ends.skip ?_))
  have hF₁ : μ₁ (template+99)=(Fbase:ℤ) :=(hKeep _ (by omega)).trans hF
  have hG₁ : μ₁ (template+100)=(Gbase:ℤ) :=(hKeep _ (by omega)).trans hG
  have hHdrSpace : LightWeightedGlobalPrefixSetup.headerAt prefixFree m (j+1)+8≤lim.space :=hprefixSpace
  have hAfterSeed : liveHeader+106≤LightWeightedGlobalPrefixSetup.headerAt prefixFree m (j+1) :=by
    have hh : prefixFree≤LightWeightedGlobalPrefixSetup.headerAt prefixFree m (j+1) :=by
      unfold LightWeightedGlobalPrefixSetup.headerAt LightWeightedGlobalPrefixSetup.workAt
      generalize 4^(LightWeightedGlobalPrefixSetup.N m (j+1))=mask
      omega
    omega
  have hcHeader:=LightWeightedGlobalPrefixHeader.meets (d:=d+1) hpHeader hpCopy hpPower hpRepeat μ₁ hw
    htemplate hAfterSeed hHdrSpace (by omega) hHeader hF₁ hG₁ hD hN1 hfits hpower hquery
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (hcHeader _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (hcHeader) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, stepArgs,LightWeightedGlobalPrefixHeader.args,hHdr, LightWeightedGlobalPrefixSetup.allocateTime,LightWeightedGlobalPrefixHeader.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [stepArgs,LightWeightedGlobalPrefixHeader.args,hHdr, LightWeightedGlobalPrefixSetup.allocateTime,LightWeightedGlobalPrefixHeader.time] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, stepArgs,LightWeightedGlobalPrefixHeader.args,hHdr, LightWeightedGlobalPrefixSetup.allocateTime,LightWeightedGlobalPrefixHeader.time] <;> omega)
    on_goal -1 => (rintro newPower μ₂ ⟨hNewPower,μcopy,copyRet,hCopied,hCopyKeep,hμ₂⟩ <;> try with_unfolding_none refine Ends.skip ?_))
  have hOutside : SameOutside μ₁ μ₂ liveHeader 106 :=by
    subst μ₂
    intro x hx
    rw [Function.update_of_ne (by omega)]
    rw [LightWeightedGlobalPrefixHeader.patch_outside _ _ _ _ (fun ir hir=>(LightWeightedGlobalPrefixHeader.headerWrites_good ir hir).1) x hx]
    exact hCopyKeep x hx
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.storeToThen (liveSeed+4) (power) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, stepArgs,LightWeightedGlobalPrefixSetup.allocateTime,LightWeightedGlobalPrefixHeader.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [stepArgs,LightWeightedGlobalPrefixSetup.allocateTime,LightWeightedGlobalPrefixHeader.time] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, stepArgs,LightWeightedGlobalPrefixSetup.allocateTime,LightWeightedGlobalPrefixHeader.time] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.storeToThen (liveSeed+6) (power) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, stepArgs,LightWeightedGlobalPrefixSetup.allocateTime,LightWeightedGlobalPrefixHeader.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [stepArgs,LightWeightedGlobalPrefixSetup.allocateTime,LightWeightedGlobalPrefixHeader.time] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, stepArgs,LightWeightedGlobalPrefixSetup.allocateTime,LightWeightedGlobalPrefixHeader.time] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.storeToThen (liveSeed+24) (liveHeader) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, stepArgs,LightWeightedGlobalPrefixSetup.allocateTime,LightWeightedGlobalPrefixHeader.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [stepArgs,LightWeightedGlobalPrefixSetup.allocateTime,LightWeightedGlobalPrefixHeader.time] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, stepArgs,LightWeightedGlobalPrefixSetup.allocateTime,LightWeightedGlobalPrefixHeader.time] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.storeToThen (liveSeed+39) (j+1:ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, stepArgs,LightWeightedGlobalPrefixSetup.allocateTime,LightWeightedGlobalPrefixHeader.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [stepArgs,LightWeightedGlobalPrefixSetup.allocateTime,LightWeightedGlobalPrefixHeader.time] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, stepArgs,LightWeightedGlobalPrefixSetup.allocateTime,LightWeightedGlobalPrefixHeader.time] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  have hBudgetRead : Seg (seedChanged μ₂ liveSeed power liveHeader (j+1)) (liveSeed+41)
      (LightTernaryBudgetStep.oldValues xB xC xP tB tC tP) :=by
    intro i hi
    have hii : i<6 :=by simpa [LightTernaryBudgetStep.oldValues] using hi
    simp only [seedChanged]
    rw [Function.update_of_ne (by omega),Function.update_of_ne (by omega),
      Function.update_of_ne (by omega),Function.update_of_ne (by omega),
      hOutside _ (Or.inr (by omega)),hKeep _ (by omega)]
    exact hbudget i hi
  have hcBudget:=LightTernaryBudgetStep.meets (d:=d+1) hpBudget
    (seedChanged μ₂ liveSeed power liveHeader (j+1)) hw h9 (by omega) hBudgetRead hnext hmid
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (hcBudget _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (hcBudget) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, stepArgs,seedChanged,LightWeightedGlobalPrefixSetup.allocateTime, LightWeightedGlobalPrefixHeader.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [stepArgs,seedChanged,LightWeightedGlobalPrefixSetup.allocateTime, LightWeightedGlobalPrefixHeader.time] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, stepArgs,seedChanged,LightWeightedGlobalPrefixSetup.allocateTime, LightWeightedGlobalPrefixHeader.time] <;> omega)
    on_goal -1 => (rintro budgetRet ν ⟨hBudgetRet,hν⟩ <;> try with_unfolding_none refine Ends.skip ?_))
  have hResultWord : ((power*p:ℕ):ℤ)≤lim.word :=by
    have hh:=hfits ((power*p:ℕ):ℤ) (by simp [LightWeightedGlobalPrefixHeader.locals])
    exact (le_abs_self _).trans hh
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (power*p:ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, stepArgs,hNewPower,LightWeightedGlobalPrefixSetup.allocateTime,LightWeightedGlobalPrefixHeader.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [stepArgs,hNewPower,LightWeightedGlobalPrefixSetup.allocateTime,LightWeightedGlobalPrefixHeader.time] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, stepArgs,hNewPower,LightWeightedGlobalPrefixSetup.allocateTime,LightWeightedGlobalPrefixHeader.time] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  exact ⟨rfl,μ₁,μ₂,hHeader,hCodes,hPowers,hKeep,
    ⟨μcopy,copyRet,hCopied,hCopyKeep,hμ₂⟩,hOutside,hν⟩

end ThreeSum.LightWeightedGlobalPrefixPrepare
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


