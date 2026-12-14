-- Prove2me | Definitions.hex_a5.hex_79.Def_WSubmissionWeightedPreparedWanted
-- name    : WSubmissionWeightedPreparedWanted
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T08:44:31.154594+00:00
-- url     : https://prove2.me/theorems/a57953f3-1f64-55a1-8f27-64b8d9b80912
-- title:
--   W module Submission.Weighted.PreparedWanted
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_4a.hex_47.Def_WSubmissionWeightedQueryPlan
import Definitions.hex_9c.hex_5b.Def_WSubmissionWeightedNearCanonical
import Definitions.hex_6a.hex_7b.Def_WSubmissionThreeSumApspLangRegions
import Definitions.hex_53.hex_1b.Def_WSubmissionThreeSumLightSubsetAddress
import Definitions.hex_72.hex_f3.Def_WSubmissionWeightedNearPair
import Definitions.hex_51.hex_53.Def_WSubmissionThreeSumTernaryBank
import Definitions.hex_e0.hex_b9.Def_WSubmissionThreeSumTernaryCodeSemantics
import Definitions.hex_c4.hex_f5.Def_WSubmissionThreeSumTernaryEuler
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

/-! Actual query-local setup followed by Euler reconstruction and full inverse
query. Every near dictionary, power-table and active-mask read is supplied by
preceding machine writes; source and product banks remain read-only. -/
noncomputable section
namespace ThreeSum.LightWeightedPreparedWanted
open Light ThreeSum.LightSubsetAddress ThreeSum.TernaryJointType ThreeSum.TernaryBank
open ThreeSum.WeightedBankEnumeration (cacheCost)
open ThreeSum.TernaryEuler ThreeSum.TernaryCodeSemantics ThreeSum.TernaryFrozenQueryStages
open ThreeSum.WeightedBankStageModel ThreeSum.LightWeightedNearPair ThreeSum.LightWeightedQueryPlan
set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
variable {lim : Limits} {P : Program}

structure Entries where
  wanted : LightWeightedWantedQuery.Entries
  wantedMain : ℕ
  setup : ℕ
  powers : ℕ
  digits : ℕ
  enum : ℕ
  branch : ℕ

structure Library (P : Program) (e : Entries) : Prop where
  wanted : LightWeightedWantedQuery.Library P e.wanted
  wantedMain : P[e.wantedMain]?=some (LightWeightedWantedQuery.body e.wanted)
  setup : P[e.setup]?=some (LightWeightedNearSetup.body e.powers e.digits e.enum)
  powers : P[e.powers]?=some powTableBody
  digits : P[e.digits]?=some (LightWeightedNearDigits.body e.wanted.near.digit)
  enum : P[e.enum]?=some (LightWeightedNearEnumeration.body e.branch)
  branch : P[e.branch]?=some (LightWeightedNearEnumeration.branchBody e.enum)

def body (e : Entries) : Stmt :=
  .call e.setup [v 0,v 37,v 35,v 1,v 3,v 38,v 9] 39 ;;
  .set 2 (v 39) ;;
  .set 19 (v 39) ;;
  .call e.wantedMain [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10,v 11,v 12,v 13,v 14,v 15,v 16,
    v 17,v 18,v 19,v 20,v 21,v 22,v 23,v 24,v 25,v 26,v 27,v 28,v 29,v 30,v 31,v 32,v 33,v 34,v 35,v 36] 0

def D {N : ℕ} (Q : TritWord N) (T : ℕ) : ℕ :=cacheCost Q-(T+1)
def rows {N : ℕ} (Q : TritWord N) (T : ℕ) : ℕ :=
  (WeightedNearEnumeration.codes (WeightedBankEnumeration.wordList Q) (D Q T)).length

def args {N : ℕ} (out bankValues caps : ℕ) (f g : Config) (Q : TritWord N) : List ℤ :=
  LightWeightedWantedQuery.args 0 out bankValues f g Q++[(D Q f.T : ℤ),(caps : ℤ)]

def time {N : ℕ} (f g : Config) (Q : TritWord N) : ℕ :=
  LightWeightedNearSetup.time Q (D Q f.T)+LightWeightedWantedQuery.time (rows Q f.T) f g Q+400

theorem meets {e : Entries} {pMain N out bankValues caps d : ℕ}
    (hmain : P[pMain]?=some (body e)) (lib : Library P e)
    (f g : Config) (μ : ℕ→ℤ) (Q : TritWord N) (E : Enumeration N f.T f.nb)
    (F G : TritWord N→ℤ)
    (Rf : Resources lim (rows Q f.T) f F) (Rg : Resources lim (rows Q f.T) g G)
    (hQ : f.T<cacheCost Q)
    (hga : g.a=f.a) (hgp : g.powers=f.powers) (hgactive : g.activeBase=f.activeBase)
    (hgbank : g.bank=f.bank) (hgnb : g.nb=f.nb) (hgT : g.T=f.T)
    (hbankRead : ∀ j<f.nb, μ (f.bank+j)=(address (E.word j) : ℤ))
    (hbankSorted : ∀ j k, j<k → k<f.nb → address (E.word j)<address (E.word k))
    (hFbank : ∀ j<f.nb, μ (f.bv+j)=binomialZeta F (E.word j))
    (hGbank : ∀ j<f.nb, μ (g.bv+j)=binomialZeta G (E.word j))
    (hbankBefore : f.bank+f.nb≤f.a) (hFbefore : f.bv+f.nb≤f.a) (hGbefore : g.bv+f.nb≤f.a)
    (hHbefore : bankValues+(N+1)*f.nb≤f.a)
    (hHbank : LightWeightedBankSweep.Stages E
      (fun k => stageValue k (LightWeightedWantedQuery.H F G)) bankValues N μ)
    (hdst : f.a+rows Q f.T≤caps) (hcaps : caps+N≤f.activeBase)
    (hactive : f.activeBase+N≤f.powers)
    (hsetupWord : ((4^(N+1) : ℕ) : ℤ)≤lim.word)
    (hGRead : ReadBefore N (rows Q f.T) g f.ws) (hFbeforeG : f.vals+rows Q f.T≤g.ws)
    (hFout : f.vals+rows Q f.T≤out) (hGout : g.vals+rows Q f.T≤out)
    (hOutSpace : out+rows Q f.T≤lim.space) (hOutKeep : f.ws≤out)
    (hproductWord : (f.U : ℤ)*(g.U : ℤ)≤lim.word)
    (hqueryWord : 4*((4^N : ℕ) : ℤ)*((f.U*g.U : ℕ) : ℤ)+3≤lim.word)
    (hd : d+3*N+f.L+13≤lim.depth) :
    Meets lim P pMain d (args out bankValues caps f g Q) μ (time f g Q)
      (fun v ν => v=stageValue N (LightWeightedWantedQuery.H F G) Q ∧ Kept μ ν f.a) := by
  have hw := Rf.hw
  have hws : f.ws≤lim.space := by have := Rf.hmetadataRanks; have := Rf.hrankVals; have := Rf.hvals; have := Rf.hfr; omega
  have hD : D Q f.T≤3413539902549447179746664*N := (Nat.sub_le _ _).trans (LightWeightedFrozenQuery.cacheCost_le_linear Q)
  have hsetup := LightWeightedNearSetup.meets (d := d+1)
    lib.setup lib.powers lib.digits lib.wanted.near.digit lib.wanted.near.erase lib.enum lib.branch
    μ Q hw (Rf.hp.trans hws) hsetupWord Rf.costWord hD hdst hcaps hactive (by omega)
  apply Meets.of_body hmain
  unfold body args time
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (hsetup _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (hsetup) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightWeightedWantedQuery.args,LightWeightedNearPair.args,rows,D, LightWeightedNearSetup.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [LightWeightedWantedQuery.args,LightWeightedNearPair.args,rows,D, LightWeightedNearSetup.time] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, LightWeightedWantedQuery.args,LightWeightedNearPair.args,rows,D, LightWeightedNearSetup.time] <;> omega)
    on_goal -1 => (rintro count ν ⟨hcount,hNear,hPowers,hActive,hkeep⟩ <;> try with_unfolding_none refine Ends.skip ?_))
  have hcount' : count=(rows Q f.T : ℤ) := hcount
  have hrowsWord : (rows Q f.T : ℤ)≤lim.word :=
    (Int.ofNat_le.mpr (show rows Q f.T≤lim.space by have := Rf.ha; omega)).trans hw
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (rows Q f.T) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hcount',LightWeightedWantedQuery.args,LightWeightedNearPair.args] <;> first | omega | (ring_nf; omega)) | omega | (simp [hcount',LightWeightedWantedQuery.args,LightWeightedNearPair.args] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, hcount',LightWeightedWantedQuery.args,LightWeightedNearPair.args] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (rows Q f.T) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hcount',LightWeightedWantedQuery.args,LightWeightedNearPair.args] <;> first | omega | (ring_nf; omega)) | omega | (simp [hcount',LightWeightedWantedQuery.args,LightWeightedNearPair.args] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, hcount',LightWeightedWantedQuery.args,LightWeightedNearPair.args] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  let nearWords := WeightedNearCanonical.word Q (D Q f.T)
  have hnearRead : ∀ j<rows Q f.T, ν (f.a+j)=(address (nearWords j) : ℤ) :=
    WeightedNearCanonical.read_of_seg Q ν hNear
  have hbankRead' : ∀ j<f.nb, ν (f.bank+j)=(address (E.word j) : ℤ) := by
    intro j hj
    rw [hkeep _ (by omega)]
    exact hbankRead j hj
  have hFbank' : ∀ j<f.nb, ν (f.bv+j)=binomialZeta F (E.word j) := by
    intro j hj
    rw [hkeep _ (by omega)]
    exact hFbank j hj
  have hGbank' : ∀ j<g.nb, ν (g.bv+j)=binomialZeta G (E.word j) := by
    intro j hj
    rw [hkeep _ (by omega)]
    exact hGbank j (by omega)
  have hnearSorted : ∀ j k, j<k → k<rows Q f.T → address (nearWords j)<address (nearWords k) :=
    WeightedNearCanonical.sorted Q (D Q f.T)
  have hnearPresent : ∀ W, Below W Q → f.T<cacheCost W → ∃ j<rows Q f.T, nearWords j=W :=
    fun W hW hR => WeightedNearCanonical.outside_complete Q W hQ hW hR
  have hnearRows : ∀ j<rows Q f.T, Below (nearWords j) Q ∧ f.T<cacheCost (nearWords j) :=
    fun j hj => WeightedNearCanonical.outside_rows Q hQ hj
  have Rf' : Ready lim (rows Q f.T) f ν Q E.word nearWords F :=
    ready Rf hnearRead hbankRead' hActive hPowers hFbank' hbankSorted hnearSorted E.complete hnearPresent hnearRows
  have Rg' : Ready lim (rows Q f.T) g ν Q E.word nearWords G := by
    apply ready Rg
    · simpa only [hga] using hnearRead
    · simpa only [hgbank,hgnb] using hbankRead'
    · simpa only [hgactive] using hActive
    · simpa only [hgp] using hPowers
    · exact hGbank'
    · simpa only [hgnb] using hbankSorted
    · exact hnearSorted
    · simpa only [hgT,hgnb,WeightedBankEnumeration.cacheCost] using E.complete
    · simpa only [hgT] using hnearPresent
    · simpa only [hgT] using hnearRows
  have hHbank' : LightWeightedBankSweep.Stages E
      (fun k => stageValue k (LightWeightedWantedQuery.H F G)) bankValues N ν := by
    intro k hk j hj
    have hm := Nat.mul_le_mul_right f.nb hk
    have hs : (N+1)*f.nb=N*f.nb+f.nb := by ring
    rw [hkeep _ (by omega)]
    exact hHbank k hk j hj
  have hWanted := LightWeightedWantedQuery.meets (d := d+1) lib.wantedMain lib.wanted f g ν Q E nearWords F G
    Rf' Rg' hGRead hFbeforeG hFout hGout hOutSpace hOutKeep
    (by have := Rf.ha; omega) hHbank' hproductWord hqueryWord (by omega)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (hWanted _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (hWanted) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightWeightedWantedQuery.args,LightWeightedNearPair.args, LightWeightedNearSetup.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [LightWeightedWantedQuery.args,LightWeightedNearPair.args, LightWeightedNearSetup.time] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, LightWeightedWantedQuery.args,LightWeightedNearPair.args, LightWeightedNearSetup.time] <;> omega)
    on_goal -1 => (rintro result ξ ⟨hout,hkeepWanted⟩ <;> try with_unfolding_none refine Ends.skip ?_))
  refine ⟨hout,?_⟩
  intro x hx
  exact (hkeepWanted x (by have := Rf.ha; omega)).trans (hkeep x hx)

/-- Kernel plus reconstruction, wanted query, and actual setup caller. -/
def entries : Entries :=⟨LightWeightedWantedQuery.entries,39,37,30,36,31,32⟩
def program : Program :=LightWeightedWantedQuery.program++[body entries]
@[simp] theorem program_length : program.length=41 := rfl
theorem program_library : Library program entries := by
  refine ⟨?_,rfl,rfl,rfl,rfl,rfl,rfl⟩
  refine ⟨?_,rfl,rfl,rfl⟩
  constructor <;> rfl
@[simp] theorem program_main : program[40]?=some (body entries) := rfl
def program_meets {N out bankValues caps d : ℕ} :=
  meets (lim := lim) (P := program) (pMain := 40) (N := N) (out := out)
    (bankValues := bankValues) (caps := caps) (d := d) program_main program_library

end ThreeSum.LightWeightedPreparedWanted
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


