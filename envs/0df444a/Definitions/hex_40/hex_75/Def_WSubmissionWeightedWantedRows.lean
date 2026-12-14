-- Prove2me | Definitions.hex_40.hex_75.Def_WSubmissionWeightedWantedRows
-- name    : WSubmissionWeightedWantedRows
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T08:46:07.606339+00:00
-- url     : https://prove2.me/theorems/40753efe-a02b-5e35-bf7c-205f3c4d5b96
-- title:
--   W module Submission.Weighted.WantedRows
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_31.hex_ea.Def_WSubmissionWeightedWantedRowDispatch
import Definitions.hex_95.hex_3e.Def_WSubmissionWeightedPreparedState
import Definitions.hex_6a.hex_7b.Def_WSubmissionThreeSumApspLangRegions
import Definitions.hex_53.hex_1b.Def_WSubmissionThreeSumLightSubsetAddress
import Definitions.hex_72.hex_f3.Def_WSubmissionWeightedNearPair
import Definitions.hex_51.hex_53.Def_WSubmissionThreeSumTernaryBank
import Definitions.hex_e0.hex_b9.Def_WSubmissionThreeSumTernaryCodeSemantics
import Definitions.hex_d7.hex_e9.Def_WSubmissionThreeSumTernaryFrozenQueryStages
import Definitions.hex_48.hex_86.Def_WSubmissionThreeSumTernaryJointType
import Definitions.hex_43.hex_a7.Def_WSubmissionWeightedBankEnumeration
import Definitions.hex_a4.hex_4a.Def_WSubmissionWeightedBankStageModel
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
/-
Adapted from proof-factory/3sum-bound, commit
8af82141280754b0c46d3dacb926426265da6f99. Apache-2.0.
Weighted-cache caller; ordinary homogeneous degree remains unchanged.
-/

/-! Actual literal wanted-row traversal with map-vector bank dispatch. Each
row has original-position, canonical target-code, and map-group cells. Equal
rows and equal input values remain separate occurrences. -/
noncomputable section
namespace ThreeSum.LightWeightedWantedRows
open Light ThreeSum.LightSubsetAddress ThreeSum.TernaryJointType ThreeSum.TernaryBank
open ThreeSum.WeightedBankEnumeration (cacheCost)
open ThreeSum.TernaryCodeSemantics ThreeSum.TernaryFrozenQueryStages ThreeSum.WeightedBankStageModel
open ThreeSum.LightWeightedNearPair ThreeSum.LightWeightedWantedRowDispatch ThreeSum.LightWeightedPreparedState
set_option maxHeartbeats 7000000
set_option maxRecDepth 18000
variable {lim : Limits} {P : Program}

def roundBody (pRow : ℕ) : Stmt :=
  .call pRow [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10,v 11,v 12,v 13,v 14,v 15,v 16,
    v 17,v 18,v 19,v 20,v 21,v 22,v 23,v 24,v 25,v 26,v 27,v 28,v 29,v 30,v 31,v 32,v 33,v 34,v 35,v 36,v 37,v 38,
    v 39 +' k 3 *' v 48,v 47 +' v 48,v 41,v 42,v 43,v 44,v 45] 49

def body (pRow : ℕ) : Stmt :=.for 48 (v 46) (roundBody pRow)

def args {N : ℕ} (f g : Config) (Qstar : TritWord N)
    (out bankValues caps records count dst fbase gbase hbase stride tail : ℕ) : List ℤ :=
  LightWeightedWantedRowDispatch.args f g Qstar out bankValues caps records dst fbase gbase hbase stride tail++
    [(count : ℤ),dst]

def time (count t : ℕ) : ℕ :=count*(LightWeightedWantedRowDispatch.time t+200)+100

def score {N : ℕ} (F G : ℕ→TritWord N→ℤ) (group : ℕ→ℕ) (Q : ℕ→TritWord N) (j : ℕ) : ℤ :=
  stageValue N (LightWeightedWantedQuery.H (F (group j)) (G (group j))) (Q j)

def Inv {N : ℕ} (f g : Config) (Qstar : TritWord N)
    (out bankValues caps records count dst fbase gbase hbase stride tail : ℕ)
    (μ : ℕ→ℤ) (value : ℕ→ℤ) (j : ℕ) (σ : State) : Prop :=
  ∃ (r : ℤ) (ν : ℕ→ℤ),
    σ=⟨frame (args f g Qstar out bankValues caps records count dst fbase gbase hbase stride tail++[(j : ℤ),r]),ν⟩ ∧
    Kept μ ν dst ∧ ∀ k<j, ν (dst+k)=value k

theorem meets {e : LightWeightedPreparedWanted.Entries}
    {pMain pRow pPrepare N out bankValues caps records count dst fbase gbase hbase stride tail groups d t : ℕ}
    (hmain : P[pMain]?=some (body pRow))
    (hrow : P[pRow]?=some (LightWeightedWantedRowDispatch.body pPrepare))
    (hprepare : P[pPrepare]?=some (LightWeightedPreparedWanted.body e))
    (lib : LightWeightedPreparedWanted.Library P e)
    (f g : Config) (Qstar : TritWord N) (Q : ℕ→TritWord N) (group : ℕ→ℕ)
    (F G : ℕ→TritWord N→ℤ) (E : Enumeration N f.T f.nb) (μ : ℕ→ℤ)
    (hw : (lim.space : ℤ)≤lim.word)
    (hrecords : records+3*count≤dst) (hdst : dst+count≤f.a) (hspace : f.a≤lim.space)
    (hcodesBefore : f.bank+f.nb≤dst)
    (hfg : fbase+groups*stride≤gbase) (hgh : gbase+groups*stride≤hbase)
    (hHdst : hbase+groups*stride≤dst) (htail : tail+f.nb=stride) (hstage : stride=(N+1)*f.nb)
    (hreadGroup : ∀ j<count, μ (records+3*j+2)=(group j : ℤ))
    (hreadQ : ∀ j<count, μ (records+3*j+1)=(address (Q j) : ℤ))
    (hgroup : ∀ j<count, group j<groups)
    (hRank : ∀ j<count, cacheCost (Q j)=cacheCost Qstar)
    (hgroupsWord : (groups : ℤ)≤lim.word) (hcountWord : (count : ℤ)+1≤lim.word)
    (hstrideWord : (stride : ℤ)≤lim.word) (htailWord : (tail : ℤ)≤lim.word)
    (hsnapshot : ∀ j<count, Snapshot lim out (hbase+group j*stride) caps
      (sourceConfig f fbase stride tail (group j)) (sourceConfig g gbase stride tail (group j))
      μ (Q j) E (F (group j)) (G (group j)))
    (htime : ∀ j<count, LightWeightedPreparedWanted.time
      (sourceConfig f fbase stride tail (group j)) (sourceConfig g gbase stride tail (group j)) (Q j)≤t)
    (hd : d+3*N+f.L+15≤lim.depth) :
    Meets lim P pMain d (args f g Qstar out bankValues caps records count dst fbase gbase hbase stride tail)
      μ (time count t)
      (fun _ ν => Kept μ ν dst ∧ ∀ j<count, ν (dst+j)=score F G group Q j) := by
  apply Meets.of_body hmain
  unfold body time
  refine Ends.for (Inv f g Qstar out bankValues caps records count dst fbase gbase hbase stride tail μ (score F G group Q)) count
    (LightWeightedWantedRowDispatch.time t+180) ?start ?round ?done ?bound (hT := by (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega))))
  case start =>
    refine ⟨0,μ,?_,?_,?_⟩
    · simp only [update_frame_setLocal]
      congr 1
      simp only [args,LightWeightedWantedRowDispatch.args,LightWeightedPreparedWanted.args,
        LightWeightedWantedQuery.args,LightWeightedNearPair.args,setLocal]
      exact (frame_append_zeros _ 1).symm
    · intro x _; rfl
    · intro k hk; omega
  case round =>
    rintro j _ hj _ ⟨r,ν,rfl,hkeep,hvalues⟩
    have hg := hgroup j hj
    have hnext : group j*stride+stride≤groups*stride := by
      have h := Nat.mul_le_mul_right stride (show group j+1≤groups by omega)
      simpa only [Nat.add_mul,Nat.one_mul] using h
    have hFbefore : fbase+group j*stride+tail+f.nb≤dst := by omega
    have hGbefore : gbase+group j*stride+tail+f.nb≤dst := by omega
    have hHbefore : hbase+group j*stride+(N+1)*f.nb≤dst := by
      rw [← hstage]
      omega
    have S := (hsnapshot j hj).transfer hkeep hcodesBefore hFbefore hGbefore hHbefore
    have hquery := (S.meets hprepare lib (d := d+2) (by dsimp [sourceConfig]; omega)).mono_time (htime j hj)
    have hrG : ν ((records+3*j)+2)=(group j : ℤ) := by rw [hkeep _ (by omega)]; exact hreadGroup j hj
    have hrQ : ν ((records+3*j)+1)=(address (Q j) : ℤ) := by rw [hkeep _ (by omega)]; exact hreadQ j hj
    have hD : LightWeightedPreparedWanted.D (Q j) f.T=LightWeightedPreparedWanted.D Qstar f.T := by
      unfold LightWeightedPreparedWanted.D
      rw [hRank j hj]
    have hqNat : address (Q j)≤4^(N+1) := by
      have hlt : address (Q j)<4^N := by
        simpa only [address,TernaryBankEnumeration.wordList_length] using
          TernaryAddresses.code_lt (TernaryBankEnumeration.wordList (Q j)) (TernaryBankEnumeration.wordList_digits (Q j))
      exact (Nat.le_of_lt hlt).trans (Nat.pow_le_pow_right (by decide) (by omega))
    have hQWord : (address (Q j) : ℤ)≤lim.word :=
      (Int.ofNat_le.mpr hqNat).trans (hsnapshot j hj).setupWord
    have hmulWord : (group j : ℤ)*(stride : ℤ)≤lim.word :=
      (by exact_mod_cast (show group j*stride≤lim.space by omega) : (group j : ℤ)*(stride : ℤ)≤(lim.space : ℤ)).trans hw
    have hfWord : (fbase : ℤ)+(group j : ℤ)*(stride : ℤ)+(tail : ℤ)≤lim.word :=
      (by exact_mod_cast (show fbase+group j*stride+tail≤lim.space by omega) :
        (fbase : ℤ)+(group j : ℤ)*(stride : ℤ)+(tail : ℤ)≤(lim.space : ℤ)).trans hw
    have hgWord : (gbase : ℤ)+(group j : ℤ)*(stride : ℤ)+(tail : ℤ)≤lim.word :=
      (by exact_mod_cast (show gbase+group j*stride+tail≤lim.space by omega) :
        (gbase : ℤ)+(group j : ℤ)*(stride : ℤ)+(tail : ℤ)≤(lim.space : ℤ)).trans hw
    have hhWord : (hbase : ℤ)+(group j : ℤ)*(stride : ℤ)≤lim.word :=
      (by exact_mod_cast (show hbase+group j*stride≤lim.space by omega) :
        (hbase : ℤ)+(group j : ℤ)*(stride : ℤ)≤(lim.space : ℤ)).trans hw
    have hgWord' : (group j : ℤ)≤lim.word := by
      have hz : (group j : ℤ)<(groups : ℤ) := by exact_mod_cast hg
      omega
    have hc := LightWeightedWantedRowDispatch.meets (d := d+1)
      (record := records+3*j) (dst := dst+j) (bankValues := bankValues) hrow f g Qstar (Q j) ν (score F G group Q j)
      hw (by omega) (by omega) hrG hrQ hgWord'
      hQWord hstrideWord htailWord hmulWord hfWord hgWord hhWord hD (S.result_bound) (by omega) hquery
    have htrip : (3 : ℤ)*(j : ℤ)≤lim.word :=
      (by exact_mod_cast (show 3*j≤lim.space by omega) : (3 : ℤ)*(j : ℤ)≤(lim.space : ℤ)).trans hw
    have hrecordWord : (records : ℤ)+3*(j : ℤ)≤lim.word :=
      (by exact_mod_cast (show records+3*j≤lim.space by omega) : (records : ℤ)+3*(j : ℤ)≤(lim.space : ℤ)).trans hw
    have hdstWord : (dst : ℤ)+(j : ℤ)≤lim.word :=
      (by exact_mod_cast (show dst+j≤lim.space by omega) : (dst : ℤ)+(j : ℤ)≤(lim.space : ℤ)).trans hw
    unfold roundBody
    (focus
      (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
      first | refine Ends.callToThen (hc _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (hc) ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, args,LightWeightedWantedRowDispatch.args,LightWeightedPreparedWanted.args, LightWeightedWantedQuery.args,LightWeightedNearPair.args,LightWeightedWantedRowDispatch.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [args,LightWeightedWantedRowDispatch.args,LightWeightedPreparedWanted.args, LightWeightedWantedQuery.args,LightWeightedNearPair.args,LightWeightedWantedRowDispatch.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => (focus
                      try have := Std.space_le (by assumption)
                      try have := Std.const_le (by assumption)
                      simp [Limits.Addr, abs_le, -abs_mul, args,LightWeightedWantedRowDispatch.args,LightWeightedPreparedWanted.args, LightWeightedWantedQuery.args,LightWeightedNearPair.args,LightWeightedWantedRowDispatch.time] <;> omega)
      on_goal -1 => (rintro result ξ ⟨ν',hkeep',rfl⟩ <;> try with_unfolding_none refine Ends.skip ?_))
    refine ⟨by simp [args,LightWeightedWantedRowDispatch.args,LightWeightedPreparedWanted.args,LightWeightedWantedQuery.args,LightWeightedNearPair.args,setLocal],result,Function.update ν' (dst+j) (score F G group Q j),?_,?_,?_⟩
    · simp [Inv,update_frame_setLocal,args,LightWeightedWantedRowDispatch.args,LightWeightedPreparedWanted.args,
        LightWeightedWantedQuery.args,LightWeightedNearPair.args]
    · intro x hx
      rw [Function.update_of_ne (by omega),hkeep' x (by omega)]
      exact hkeep x hx
    · intro k hk
      by_cases he : k=j
      · subst k; simp
      · have hkj : k<j := by omega
        rw [Function.update_of_ne (by omega),hkeep' _ (by omega)]
        exact hvalues k hkj
  case done =>
    rintro _ _ ⟨r,ν,rfl,hkeep,hvalues⟩
    exact ⟨hkeep,hvalues⟩
  case bound =>
    rintro j _ hj _ ⟨r,ν,rfl,hkeep,hvalues⟩
    (focus
      try have := Std.space_le (by assumption)
      try have := Std.const_le (by assumption)
      simp [Limits.Addr, abs_le, -abs_mul, args,LightWeightedWantedRowDispatch.args,LightWeightedPreparedWanted.args, LightWeightedWantedQuery.args,LightWeightedNearPair.args] <;> omega)

/-- Closed thirty-procedure wanted-row frontend. Retained group banks are
built once by `LightWeightedGroupedBanks`, then read by this program. -/
def program : Program :=LightWeightedPreparedWanted.program++
  [LightWeightedWantedRowDispatch.body 40,body 41]

@[simp] theorem program_length : program.length=43 := rfl

theorem program_library : LightWeightedPreparedWanted.Library program LightWeightedPreparedWanted.entries := by
  refine ⟨?_,rfl,rfl,rfl,rfl,rfl,rfl⟩
  refine ⟨?_,rfl,rfl,rfl⟩
  constructor <;> rfl

def program_meets {N out bankValues caps records count dst fbase gbase hbase stride tail groups d t : ℕ} :=
  meets (lim := lim) (P := program) (pMain := 42) (pRow := 41) (pPrepare := 40)
    (N := N) (out := out) (bankValues := bankValues) (caps := caps) (records := records)
    (count := count) (dst := dst) (fbase := fbase) (gbase := gbase) (hbase := hbase)
    (stride := stride) (tail := tail) (groups := groups) (d := d) (t := t)
    rfl rfl rfl program_library

end ThreeSum.LightWeightedWantedRows
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


