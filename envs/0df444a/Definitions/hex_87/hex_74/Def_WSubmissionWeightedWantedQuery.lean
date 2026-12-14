-- Prove2me | Definitions.hex_87.hex_74.Def_WSubmissionWeightedWantedQuery
-- name    : WSubmissionWeightedWantedQuery
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T08:41:44.034509+00:00
-- url     : https://prove2.me/theorems/8774cb42-1948-53d0-9276-11190672967b
-- title:
--   W module Submission.Weighted.WantedQuery
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_72.hex_f3.Def_WSubmissionWeightedNearPair
import Definitions.hex_36.hex_f9.Def_WSubmissionWeightedFrozenPhysical
import Definitions.hex_27.hex_d8.Def_WSubmissionWeightedBankAssembly
import Definitions.hex_6a.hex_7b.Def_WSubmissionThreeSumApspLangRegions
import Definitions.hex_53.hex_1b.Def_WSubmissionThreeSumLightSubsetAddress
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

/-! Per-wanted physical reconstruction and exact full inverse query. The large
retained banks are read, not rebuilt; query-local work is charged separately. -/
noncomputable section
namespace ThreeSum.LightWeightedWantedQuery
open Light ThreeSum.LightSubsetAddress ThreeSum.TernaryJointType ThreeSum.TernaryBank
open ThreeSum.TernaryCodeSemantics ThreeSum.TernaryFrozenQueryStages ThreeSum.WeightedBankStageModel
open ThreeSum.WeightedBankEnumeration (cacheCost)
open ThreeSum.LightWeightedNearPair
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
variable {lim : Limits} {P : Program}

structure Entries where
  near : LightWeightedNearPair.Entries
  pair : ℕ
  query : ℕ
  lookup : ℕ

structure Library (P : Program) (e : Entries) : Prop where
  near : LightWeightedNearPair.Library P e.near
  pair : P[e.pair]?=some (LightWeightedNearPair.body e.near.source e.near.product)
  query : P[e.query]?=some (LightWeightedFrozenQuery.body e.query e.lookup e.near.digit e.near.zero e.near.erase)
  lookup : P[e.lookup]?=some (LightTernaryQueryLookup.body e.near.search)

def body (e : Entries) : Stmt :=
  .call e.near.cost [v 0,v 35,v 3] 37 ;;
  .call e.pair [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10,v 11,v 12,v 13,v 14,v 15,v 16,
    v 17,v 18,v 19,v 20,v 21,v 22,v 23,v 24,v 25,v 26,v 27,v 28,v 29,v 30,v 31,v 32,v 33,v 34] 38 ;;
  .call e.query [v 0,v 0,v 37,v 8,v 35,v 4,v 5,v 36,v 1,v 2,v 34,v 3,v 7] 0

def args {N : ℕ} (rows out bankValues : ℕ) (f g : Config) (Q : TritWord N) : List ℤ :=
  LightWeightedNearPair.args N rows f++LightWeightedNearPair.args N rows g++
    [(out : ℤ),(address Q : ℤ),(bankValues : ℤ)]

def H {N : ℕ} (F G : TritWord N→ℤ) (R : TritWord N) : ℤ :=
  ThreeSum.TernaryEuler.binomialZeta F R*ThreeSum.TernaryEuler.binomialZeta G R

def time {N : ℕ} (rows : ℕ) (f g : Config) (Q : TritWord N) : ℕ :=
  LightWeightedCost.time N+pairTime N rows f g+LightWeightedFrozenQuery.queryTime f.L f.T N Q+300

theorem meets {e : Entries} {pMain N rows out bankValues d : ℕ}
    (hmain : P[pMain]?=some (body e)) (lib : Library P e)
    (f g : Config) (μ : ℕ→ℤ) (Q : TritWord N) (E : Enumeration N f.T f.nb)
    (nearWords : ℕ→TritWord N) (F G : TritWord N→ℤ)
    (Rf : Ready lim rows f μ Q E.word nearWords F) (Rg : Ready lim rows g μ Q E.word nearWords G)
    (hGRead : ReadBefore N rows g f.ws) (hFbeforeG : f.vals+rows≤g.ws)
    (hFout : f.vals+rows≤out) (hGout : g.vals+rows≤out)
    (hOutSpace : out+rows≤lim.space) (hOutKeep : f.ws≤out)
    (hbankBefore : bankValues+(N+1)*f.nb≤f.ws)
    (hbankStages : LightWeightedBankSweep.Stages E (fun k => stageValue k (H F G)) bankValues N μ)
    (hproductWord : (f.U : ℤ)*(g.U : ℤ)≤lim.word)
    (hqueryWord : 4*((4^N : ℕ) : ℤ)*((f.U*g.U : ℕ) : ℤ)+3≤lim.word)
    (hd : d+3*N+f.L+12≤lim.depth) :
    Meets lim P pMain d (args rows out bankValues f g Q) μ (time rows f g Q)
      (fun v ν => v=stageValue N (H F G) Q ∧ Kept μ ν f.ws) := by
  have hw := Rf.hw
  have hws : f.ws≤lim.space := by have := Rf.hmetadataRanks; have := Rf.hrankVals; have := Rf.hvals; have := Rf.hfr; omega
  have hpSpace : f.powers+(2*N+1)≤lim.space := Rf.hp.trans hws
  have hwordPow : ((2^(2*N+1) : ℕ) : ℤ)≤lim.word := by have := Rf.hword; omega
  have hscalar : ((3413539902549447179746664*N+3413539902549447179746924 : ℕ) : ℤ)≤lim.word :=
    (Int.ofNat_le.mpr (show 3413539902549447179746664*N+3413539902549447179746924≤f.nb+rows+2^(2*N+1)+3413539902549447179746664*N+3413539902549447179746924 by
      simpa only [Nat.add_assoc] using Nat.le_add_left (3413539902549447179746664*N+3413539902549447179746924) (f.nb+rows+2^(2*N+1)))).trans Rf.hword
  have hNword : 2*(N : ℤ)+3≤lim.word := by have := Rf.hmemoWord; omega
  have hcutWord : (f.T : ℤ)+1≤lim.word := by have := Rf.hcontrols; omega
  have hqueryBaseWord : ((f.nb+rows+2^(2*N+1)+16 : ℕ) : ℤ)≤lim.word := by have := Rf.hword; omega
  have hrank := LightWeightedCost.meets (d := d+1) lib.near.cost lib.near.digit lib.near.erase
    μ hw hpSpace hwordPow hscalar Rf.hpowers (address_lt_pow_two Q) (by omega)
  apply Meets.of_body hmain
  unfold body args time
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (hrank _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (hrank) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightWeightedNearPair.args,LightWeightedCost.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [LightWeightedNearPair.args,LightWeightedCost.time] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, LightWeightedNearPair.args,LightWeightedCost.time] <;> omega)
    on_goal -1 => (rintro rankValue μr ⟨hrankValue,hmem⟩ <;> try with_unfolding_none refine Ends.skip ?_))
  subst μr
  have hrankQ : rankValue=(WeightedFrozenQueryCost.cacheCost Q : ℤ) := by
    rw [hrankValue,LightWeightedCost.partialCost_address]
    rfl
  have hpair := LightWeightedNearPair.meets (d := d+1) lib.pair lib.near f g μ Q E.word nearWords F G
    Rf Rg hGRead hFbeforeG hFout hGout hOutSpace hOutKeep hproductWord (by omega)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (hpair _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (hpair) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightWeightedNearPair.args,LightWeightedCost.time,LightWeightedNearPair.pairTime] <;> first | omega | (ring_nf; omega)) | omega | (simp [LightWeightedNearPair.args,LightWeightedCost.time,LightWeightedNearPair.pairTime] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, LightWeightedNearPair.args,LightWeightedCost.time,LightWeightedNearPair.pairTime] <;> omega)
    on_goal -1 => (rintro result ν ⟨_,hkeep,hnearH⟩ <;> try with_unfolding_none refine Ends.skip ?_))
  have hH : ∀ R, |H F G R|≤((f.U*g.U : ℕ) : ℤ) := by
    intro R
    rw [H,abs_mul]
    simpa only [Nat.cast_mul] using mul_le_mul (Rf.hvalue R) (Rg.hvalue R) (abs_nonneg _) (by positivity)
  have hbankRead : ∀ j<f.nb, ν (f.bank+j)=(address (E.word j) : ℤ) := by
    intro j hj
    rw [hkeep _ (by have := Rf.hb; omega)]
    exact Rf.hbankRead j hj
  have hpowers : Powers ν f.powers (2*N) := by
    intro j hj
    rw [hkeep _ (by have := Rf.hp; omega)]
    exact Rf.hpowers j hj
  have hbankValues : ∀ k≤N, ∀ j<f.nb,
      ν (bankValues+k*f.nb+j)=stageValue k (H F G) (E.word j) := by
    intro k hk j hj
    have hm := Nat.mul_le_mul_right f.nb hk
    have hs : (N+1)*f.nb=N*f.nb+f.nb := by ring
    rw [hkeep _ (by omega)]
    exact hbankStages k hk j hj
  have hnearRead : ∀ j<rows, ν (f.a+j)=(address (nearWords j) : ℤ) := by
    intro j hj
    rw [hkeep _ (by have := Rf.ha; omega)]
    exact Rf.hread j hj
  have hnearValues : ∀ j<rows, ν (out+j)=H F G (nearWords j) := hnearH
  have hquery := LightWeightedFrozenQuery.meets
    lib.query lib.lookup lib.near.search lib.near.digit lib.near.zero lib.near.erase
    f.T f.bank f.nb bankValues f.a rows out f.powers f.L (f.U*g.U)
    E.word nearWords (H F G) Q ν hw (Rf.hb.trans hws) (hbankBefore.trans hws)
    (Rf.ha.trans hws) hOutSpace hpSpace hqueryBaseWord hNword hcutWord hscalar hqueryWord
    hpowers Rf.hL Rf.hnb Rf.hnn hH hbankRead Rf.hbankSorted E.complete hbankValues
    hnearRead Rf.hnearSorted Rf.hnearPresent hnearValues N le_rfl Q (fun _ => le_rfl) (d+1) (by omega)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (hquery _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (hquery) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hrankQ,LightWeightedFrozenQuery.inputs,LightWeightedNearPair.args, LightWeightedCost.time,LightWeightedNearPair.pairTime] <;> first | omega | (ring_nf; omega)) | omega | (simp [hrankQ,LightWeightedFrozenQuery.inputs,LightWeightedNearPair.args, LightWeightedCost.time,LightWeightedNearPair.pairTime] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, hrankQ,LightWeightedFrozenQuery.inputs,LightWeightedNearPair.args, LightWeightedCost.time,LightWeightedNearPair.pairTime] <;> omega)
    on_goal -1 => (rintro output ν' ⟨hout,hmem⟩ <;> try with_unfolding_none refine Ends.skip ?_))
  subst ν'
  exact ⟨hout,hkeep⟩

/-- The source values required by Euler reconstruction are exactly the final
forward-stage cells produced by the bank assembler. -/
theorem source_bank_read {N T n base : ℕ} (E : Enumeration N T n)
    (F : TritWord N→ℤ) (μ : ℕ→ℤ)
    (hs : LightWeightedBankSweep.Stages E (fun k => forwardStage k F) base N μ) :
    ∀ j<n, μ (base+N*n+j)=ThreeSum.TernaryEuler.binomialZeta F (E.word j) := by
  intro j hj
  simpa only [forwardStage_full] using hs N le_rfl j hj

/-- The assembler's product is the full transformed product consumed by both
near reconstruction and the frozen query. -/
theorem assembled_product_eq {N : ℕ} (F G : TritWord N→ℤ) :
    LightWeightedBankAssembly.product F G=H F G := by
  funext R
  simp only [LightWeightedBankAssembly.product,H,forwardStage_full]

theorem assembled_inverse_bank {N T n base : ℕ} (E : Enumeration N T n)
    (F G : TritWord N→ℤ) (μ : ℕ→ℤ)
    (hs : LightWeightedBankSweep.Stages E
      (fun k => stageValue k (LightWeightedBankAssembly.product F G)) base N μ) :
    LightWeightedBankSweep.Stages E (fun k => stageValue k (H F G)) base N μ := by
  simpa only [assembled_product_eq] using hs

/-- The finite query implementation reuses the reconstruction library's actual
rank, digit, mask-erasure and search procedures. -/
def entries : Entries :=⟨LightWeightedNearPair.entries,38,33,34⟩
def program : Program :=LightWeightedNearPair.program++[body entries]
@[simp] theorem program_length : program.length=40 := rfl
theorem program_library : Library program entries := by
  refine ⟨?_,rfl,rfl,rfl⟩
  constructor <;> rfl
@[simp] theorem program_main : program[39]?=some (body entries) := rfl
def program_meets {N rows out bankValues d : ℕ} :=
  meets (lim := lim) (P := program) (pMain := 39) (N := N) (rows := rows)
    (out := out) (bankValues := bankValues) (d := d) program_main program_library

/-- Rewrite the actual physical result to the original additive count. This
uses the proved full-stage factorial convolution identity. -/
theorem weighted_count_spec {N a b pMain d t : ℕ} (argv : List ℤ) (μ : ℕ→ℤ)
    (f g : TritWord N→ℤ) (Q : TritWord N) (keep : ℕ)
    (hf : ∀ A, f A≠0 → rank A=a) (hg : ∀ B, g B≠0 → rank B=b)
    (hQ : rank Q=a+b)
    (hquery : Meets lim P pMain d argv μ t (fun v ν =>
      v=stageValue N (H (fun A => ThreeSum.TernaryConvolution.factorial A*f A)
        (fun B => ThreeSum.TernaryConvolution.factorial B*g B)) Q ∧ Kept μ ν keep)) :
    Meets lim P pMain d argv μ t (fun v ν =>
      v=ThreeSum.TernaryConvolution.factorial Q*ThreeSum.TernaryConvolution.convolution f g Q ∧
        Kept μ ν keep) := by
  apply hquery.mono le_rfl
  intro v ν hv
  refine ⟨hv.1.trans ?_,hv.2⟩
  exact LightWeightedFrozenQuery.stageValue_count f g hf hg Q hQ

end ThreeSum.LightWeightedWantedQuery
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


