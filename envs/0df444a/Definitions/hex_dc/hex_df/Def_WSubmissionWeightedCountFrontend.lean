-- Prove2me | Definitions.hex_dc.hex_df.Def_WSubmissionWeightedCountFrontend
-- name    : WSubmissionWeightedCountFrontend
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T08:47:43.397998+00:00
-- url     : https://prove2.me/theorems/dcdfd7e3-9e4c-5bf8-9593-1408f725827e
-- title:
--   W module Submission.Weighted.CountFrontend
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_2d.hex_86.Def_WSubmissionThreeSumReportingHostRelocation
import Definitions.hex_3a.hex_e6.Def_WSubmissionWeightedGroupBankResources
import Definitions.hex_40.hex_75.Def_WSubmissionWeightedWantedRows
import Definitions.hex_6a.hex_7b.Def_WSubmissionThreeSumApspLangRegions
import Definitions.hex_53.hex_1b.Def_WSubmissionThreeSumLightSubsetAddress
import Definitions.hex_72.hex_f3.Def_WSubmissionWeightedNearPair
import Definitions.hex_95.hex_3e.Def_WSubmissionWeightedPreparedState
import Definitions.hex_31.hex_ea.Def_WSubmissionWeightedWantedRowDispatch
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

/-! One concrete program for paid group-bank construction followed by physical
wanted-row counting. Its dictionaries and source histograms are inputs from
the actual join/histogram frontend. -/
noncomputable section
namespace ThreeSum.LightWeightedCountFrontend
open Light ThreeSum.LightSubsetAddress ThreeSum.TernaryJointType ThreeSum.TernaryBank
open ThreeSum.WeightedBankEnumeration (cacheCost)
open ThreeSum.TernaryCodeSemantics ThreeSum.TernaryFrozenQueryStages ThreeSum.WeightedBankStageModel
open ThreeSum.LightWeightedNearPair ThreeSum.LightWeightedWantedRowDispatch ThreeSum.LightWeightedPreparedState
set_option maxHeartbeats 8000000
set_option maxRecDepth 18000

def nearEntries : LightWeightedNearPair.Entries :=
  ⟨20,21,22,23,25,28,27,31,30,24,33,26,29,34,35,36,37,55,32⟩
def wantedEntries : LightWeightedWantedQuery.Entries :=⟨nearEntries,58,53,54⟩
def preparedEntries : LightWeightedPreparedWanted.Entries :=⟨wantedEntries,59,57,50,56,51,52⟩

def body : Stmt :=
  .call 50 [v 3,k 2 *' v 0 +' k 1,k 2] 60 ;;
  .call 19 [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10,v 11] 60 ;;
  .call 62 [v 12,v 13,v 14,v 15,v 16,v 17,v 18,v 19,v 20,v 21,v 22,v 23,v 24,v 25,v 26,v 27,v 28,
    v 29,v 30,v 31,v 32,v 33,v 34,v 35,v 36,v 37,v 38,v 39,v 40,v 41,v 42,v 43,v 44,v 45,v 46,v 47,v 48,v 49,v 50,v 51,v 52,v 53,v 54,v 55,v 56,v 57,v 58,v 59] 0

def tail : Program :=
  LightWeightedPreparedWanted.program.map (ReportingHostRelocation.relocate 20)++
    [LightWeightedWantedRowDispatch.body 60,LightWeightedWantedRows.body 61,body]

def program : Program :=LightWeightedGroupedBanks.program++tail

@[simp] theorem program_length : program.length=64 := rfl

theorem library : LightWeightedPreparedWanted.Library program preparedEntries := by
  refine ⟨?_,rfl,rfl,rfl,rfl,rfl,rfl⟩
  refine ⟨?_,rfl,rfl,rfl⟩
  constructor <;> rfl

@[simp] theorem main : program[63]?=some body := rfl
@[simp] theorem rows : program[62]?=some (LightWeightedWantedRows.body 61) := rfl
@[simp] theorem row : program[61]?=some (LightWeightedWantedRowDispatch.body 60) := rfl
@[simp] theorem prepared : program[60]?=some (LightWeightedPreparedWanted.body preparedEntries) := rfl


def args {N : ℕ} (f g : Config) (Qstar : TritWord N)
    (bankPowers keyBase groups fsource gsource fbase gbase hbase out caps records count dst : ℕ) : List ℤ :=
  [(N : ℤ),f.bank,f.nb,bankPowers,f.L,keyBase,groups,fsource,gsource,fbase,gbase,hbase]++
    LightWeightedWantedRows.args f g Qstar out hbase caps records count dst fbase gbase hbase
      ((N+1)*f.nb) (N*f.nb)

def time (groups N L n count t : ℕ) : ℕ :=
  powTableTime (2*N+1)+LightWeightedGroupedBanks.time groups N L n+LightWeightedWantedRows.time count t+700

theorem meets {lim : Limits} {N bankPowers keyBase groups fsource gsource fbase gbase hbase out caps records count dst d V t : ℕ}
    (f g : Config) (Qstar : TritWord N) (Q : ℕ→TritWord N) (group : ℕ→ℕ)
    (F G : ℕ→TritWord N→ℤ) (E : Enumeration N f.T f.nb) (μ : ℕ→ℤ)
    (hw : (lim.space : ℤ)≤lim.word)
    (ha : f.bank+f.nb≤keyBase) (hfs : fsource+groups*f.nb≤keyBase) (hgs : gsource+groups*f.nb≤keyBase)
    (hmeta : keyBase+4*f.nb≤bankPowers) (hpows : bankPowers+(2*N+1)≤fbase)
    (hfg : fbase+groups*((N+1)*f.nb)≤gbase) (hgh : gbase+groups*((N+1)*f.nb)≤hbase)
    (hHdst : hbase+groups*((N+1)*f.nb)≤dst)
    (hword : ((f.nb+2^(2*N+1)+16 : ℕ) : ℤ)≤lim.word)
    (hNword : 2*(N : ℤ)+3≤lim.word) (hgroupsWord : (groups : ℤ)+1≤lim.word)
    (hcodes : ∀ j<f.nb, μ (f.bank+j)=(address (E.word j) : ℤ))
    (hsourceF : ∀ g<groups, ∀ j<f.nb, μ (fsource+g*f.nb+j)=F g (E.word j))
    (hsourceG : ∀ g<groups, ∀ j<f.nb, μ (gsource+g*f.nb+j)=G g (E.word j))
    (hsorted : ∀ j k, j<k → k<f.nb → address (E.word j)<address (E.word k))
    (hF : ∀ g<groups, ∀ R, |F g R|≤(V : ℤ)) (hG : ∀ g<groups, ∀ R, |G g R|≤(V : ℤ))
    (hforwardWord : 4*((4^N*V : ℕ) : ℤ)+3≤lim.word)
    (hproductWord : (LightWeightedBankAssembly.valueBound N V : ℤ)≤lim.word)
    (hinverseWord : 4*((4^N*LightWeightedBankAssembly.valueBound N V : ℕ) : ℤ)+3≤lim.word)
    (hL : f.L≤2*N) (hn : f.nb<2^f.L)
    (hrecords : records+3*count≤keyBase) (hdst : dst+count≤f.a) (hspace : f.a≤lim.space)
    (hreadGroup : ∀ j<count, μ (records+3*j+2)=(group j : ℤ))
    (hreadQ : ∀ j<count, μ (records+3*j+1)=(address (Q j) : ℤ))
    (hgroup : ∀ j<count, group j<groups) (hRank : ∀ j<count, cacheCost (Q j)=cacheCost Qstar)
    (hcountWord : (count : ℤ)+1≤lim.word)
    (hstrideWord : (((N+1)*f.nb : ℕ) : ℤ)≤lim.word) (htailWord : ((N*f.nb : ℕ) : ℤ)≤lim.word)
    (hplan : ∀ j<count, Plan lim out (hbase+group j*((N+1)*f.nb)) caps
      (sourceConfig f fbase ((N+1)*f.nb) (N*f.nb) (group j))
      (sourceConfig g gbase ((N+1)*f.nb) (N*f.nb) (group j))
      (Q j) E (F (group j)) (G (group j)))
    (htime : ∀ j<count, LightWeightedPreparedWanted.time
      (sourceConfig f fbase ((N+1)*f.nb) (N*f.nb) (group j))
      (sourceConfig g gbase ((N+1)*f.nb) (N*f.nb) (group j)) (Q j)≤t)
    (hd : d+3*N+f.L+16≤lim.depth) :
    Meets lim program 63 d
      (args f g Qstar bankPowers keyBase groups fsource gsource fbase gbase hbase out caps records count dst)
      μ (time groups N f.L f.nb count t)
      (fun _ ν => Kept μ ν keyBase ∧ ∀ j<count, ν (dst+j)=LightWeightedWantedRows.score F G group Q j) := by
  have hbankSpace : hbase+groups*((N+1)*f.nb)≤lim.space := by omega
  have hpowerSpace : bankPowers+(2*N+1)≤lim.space := by omega
  have hpowBound : ∀ j≤2*N+1, ((2^j : ℕ) : ℤ)≤lim.word := by
    intro j hj
    have hle := Nat.pow_le_pow_right (by decide : 1≤2) hj
    have hcast : ((2^j : ℕ) : ℤ)≤((2^(2*N+1) : ℕ) : ℤ) := by exact_mod_cast hle
    exact hcast.trans (by omega)
  have hpow := powTable_meets (P := program) (p := 50) (d := d+1)
    (μ := μ) (dst := bankPowers) (L := 2*N+1) (b := 2) rfl hw hpowerSpace hpowBound
  apply Meets.of_body main
  unfold body args time
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (hpow _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (hpow) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightWeightedWantedRows.args,LightWeightedWantedRowDispatch.args, LightWeightedPreparedWanted.args,LightWeightedWantedQuery.args,LightWeightedNearPair.args, powTableTime] <;> first | omega | (ring_nf; omega)) | omega | (simp [LightWeightedWantedRows.args,LightWeightedWantedRowDispatch.args, LightWeightedPreparedWanted.args,LightWeightedWantedQuery.args,LightWeightedNearPair.args, powTableTime] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, LightWeightedWantedRows.args,LightWeightedWantedRowDispatch.args, LightWeightedPreparedWanted.args,LightWeightedWantedQuery.args,LightWeightedNearPair.args, powTableTime] <;> omega)
    on_goal -1 => (rintro powerResult μp ⟨hpowSeg,hpowOutside⟩ <;> try with_unfolding_none refine Ends.skip ?_))
  have hpowerPrefix : Kept μ μp keyBase := by
    intro x hx
    exact hpowOutside x (Or.inl (by omega))
  have hcodesP : ∀ j<f.nb, μp (f.bank+j)=(address (E.word j) : ℤ) := by
    intro j hj
    rw [hpowerPrefix _ (by omega)]
    exact hcodes j hj
  have hsourceFp : ∀ k<groups, ∀ j<f.nb, μp (fsource+k*f.nb+j)=F k (E.word j) := by
    intro k hk j hj
    have hm := Nat.mul_le_mul_right f.nb (show k+1≤groups by omega)
    rw [Nat.add_mul,Nat.one_mul] at hm
    rw [hpowerPrefix _ (by omega)]
    exact hsourceF k hk j hj
  have hsourceGp : ∀ k<groups, ∀ j<f.nb, μp (gsource+k*f.nb+j)=G k (E.word j) := by
    intro k hk j hj
    have hm := Nat.mul_le_mul_right f.nb (show k+1≤groups by omega)
    rw [Nat.add_mul,Nat.one_mul] at hm
    rw [hpowerPrefix _ (by omega)]
    exact hsourceG k hk j hj
  have hbank := (LightWeightedGroupedBanks.meets (d := d+1)
    E F G μp hw ha hfs hgs hmeta hpows hfg hgh hbankSpace
    hword hNword hgroupsWord hcodesP hsourceFp hsourceGp (powers_of_segment hpowSeg) hsorted hF hG
    hforwardWord hproductWord hinverseWord hL hn (by omega)).append tail
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (hbank _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (hbank) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightWeightedWantedRows.args,LightWeightedWantedRowDispatch.args, LightWeightedPreparedWanted.args,LightWeightedWantedQuery.args,LightWeightedNearPair.args, LightWeightedGroupedBanks.time,powTableTime] <;> first | omega | (ring_nf; omega)) | omega | (simp [LightWeightedWantedRows.args,LightWeightedWantedRowDispatch.args, LightWeightedPreparedWanted.args,LightWeightedWantedQuery.args,LightWeightedNearPair.args, LightWeightedGroupedBanks.time,powTableTime] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, LightWeightedWantedRows.args,LightWeightedWantedRowDispatch.args, LightWeightedPreparedWanted.args,LightWeightedWantedQuery.args,LightWeightedNearPair.args, LightWeightedGroupedBanks.time,powTableTime] <;> omega)
    on_goal -1 => (rintro bankResult ν ⟨hFst,hGst,hHst,hkeep,hpowers'⟩ <;> try with_unfolding_none refine Ends.skip ?_))
  have hprefix : Kept μ ν keyBase := by
    intro x hx
    exact (hkeep x (Or.inl hx) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))).trans (hpowerPrefix x hx)
  have hcodes' : ∀ j<f.nb, ν (f.bank+j)=(address (E.word j) : ℤ) := by
    intro j hj
    rw [hprefix _ (by omega)]
    exact hcodes j hj
  have hsnapshot : ∀ j<count, Snapshot lim out (hbase+group j*((N+1)*f.nb)) caps
      (sourceConfig f fbase ((N+1)*f.nb) (N*f.nb) (group j))
      (sourceConfig g gbase ((N+1)*f.nb) (N*f.nb) (group j))
      ν (Q j) E (F (group j)) (G (group j)) := by
    intro j hj
    apply (hplan j hj).snapshot hcodes'
    · exact LightWeightedWantedQuery.source_bank_read E (F (group j)) ν (hFst (group j) (hgroup j hj))
    · exact LightWeightedWantedQuery.source_bank_read E (G (group j)) ν (hGst (group j) (hgroup j hj))
    · exact LightWeightedWantedQuery.assembled_inverse_bank E (F (group j)) (G (group j)) ν (hHst (group j) (hgroup j hj))
  have hrowsGroup : ∀ j<count, ν (records+3*j+2)=(group j : ℤ) := by
    intro j hj
    rw [hprefix _ (by omega)]
    exact hreadGroup j hj
  have hrowsQ : ∀ j<count, ν (records+3*j+1)=(address (Q j) : ℤ) := by
    intro j hj
    rw [hprefix _ (by omega)]
    exact hreadQ j hj
  have hrows := LightWeightedWantedRows.meets (P := program) (pMain := 62) (pRow := 61) (pPrepare := 60)
    (d := d+1) (bankValues := hbase) rows row prepared library f g Qstar Q group F G E ν hw
    (by omega) hdst hspace (by omega) hfg hgh hHdst (by ring) rfl
    hrowsGroup hrowsQ hgroup hRank (by omega) hcountWord hstrideWord htailWord hsnapshot htime (by omega)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (hrows _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (hrows) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightWeightedWantedRows.args,LightWeightedWantedRowDispatch.args, LightWeightedPreparedWanted.args,LightWeightedWantedQuery.args,LightWeightedNearPair.args, LightWeightedGroupedBanks.time,LightWeightedWantedRows.time,powTableTime] <;> first | omega | (ring_nf; omega)) | omega | (simp [LightWeightedWantedRows.args,LightWeightedWantedRowDispatch.args, LightWeightedPreparedWanted.args,LightWeightedWantedQuery.args,LightWeightedNearPair.args, LightWeightedGroupedBanks.time,LightWeightedWantedRows.time,powTableTime] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, LightWeightedWantedRows.args,LightWeightedWantedRowDispatch.args, LightWeightedPreparedWanted.args,LightWeightedWantedQuery.args,LightWeightedNearPair.args, LightWeightedGroupedBanks.time,LightWeightedWantedRows.time,powTableTime] <;> omega)
    on_goal -1 => (rintro result ξ ⟨hrowsKeep,hout⟩ <;> try with_unfolding_none refine Ends.skip ?_))
  refine ⟨?_,hout⟩
  intro x hx
  exact (hrowsKeep x (by omega)).trans (hprefix x hx)


theorem time_bound (groups N L n count t : ℕ) :
    time groups N L n count t≤40000*(groups+1)*(N+1)*(N+L+1)*(n+1)+(count+1)*(t+1000) := by
  have hb := LightWeightedGroupedBanks.time_bound groups N L n
  have hp : 1≤(groups+1)*(N+L+1)*(n+1) := Nat.succ_le_of_lt (by positivity)
  have hs := Nat.mul_le_mul_right (N+1) hp
  unfold time LightWeightedWantedRows.time LightWeightedWantedRowDispatch.time powTableTime
  nlinarith only [hb,hs]

/-- The actual output array is the factorial-scaled original additive count
when source histograms use their proved factorial weighting. -/
theorem weighted_count_spec {lim : Limits} {P : Program}
    {N a b pMain d t count dst keep : ℕ} (argv : List ℤ) (μ : ℕ→ℤ)
    (f g : ℕ→TritWord N→ℤ) (group : ℕ→ℕ) (Q : ℕ→TritWord N)
    (hf : ∀ j<count, ∀ A, f (group j) A≠0 → rank A=a)
    (hg : ∀ j<count, ∀ B, g (group j) B≠0 → rank B=b)
    (hQ : ∀ j<count, rank (Q j)=a+b)
    (h : Meets lim P pMain d argv μ t (fun _ ν => Kept μ ν keep ∧ ∀ j<count,
      ν (dst+j)=LightWeightedWantedRows.score
        (fun k A => ThreeSum.TernaryConvolution.factorial A*f k A)
        (fun k B => ThreeSum.TernaryConvolution.factorial B*g k B) group Q j)) :
    Meets lim P pMain d argv μ t (fun _ ν => Kept μ ν keep ∧ ∀ j<count,
      ν (dst+j)=ThreeSum.TernaryConvolution.factorial (Q j)*
        ThreeSum.TernaryConvolution.convolution (f (group j)) (g (group j)) (Q j)) := by
  apply h.mono le_rfl
  intro r ν hv
  refine ⟨hv.1,?_⟩
  intro j hj
  rw [hv.2 j hj]
  exact LightWeightedFrozenQuery.stageValue_count (f (group j)) (g (group j)) (hf j hj) (hg j hj) (Q j) (hQ j hj)

end ThreeSum.LightWeightedCountFrontend
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


