-- Prove2me | Definitions.hex_e1.hex_2f.Def_WSubmissionThreeSumLightTernaryWantedRowDispatch
-- name    : WSubmissionThreeSumLightTernaryWantedRowDispatch
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T10:12:14.270831+00:00
-- url     : https://prove2.me/theorems/e12fbe5a-d5a4-57d2-b50d-bbe41d740926
-- title:
--   W module Submission.ThreeSum.LightTernaryWantedRowDispatch
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_32.hex_90.Def_WSubmissionThreeSumLightTernaryPreparedWanted
import Definitions.hex_6f.hex_6c.Def_WSubmissionThreeSumApspLangCalls
import Definitions.hex_e5.hex_c1.Def_WSubmissionThreeSumApspLangLibCopy
import Definitions.hex_53.hex_1b.Def_WSubmissionThreeSumLightSubsetAddress
import Definitions.hex_2d.hex_fa.Def_WSubmissionThreeSumLightTernaryNearPair
import Definitions.hex_51.hex_53.Def_WSubmissionThreeSumTernaryBank
import Definitions.hex_82.hex_eb.Def_WSubmissionThreeSumTernaryBankStageModel
import Definitions.hex_e0.hex_b9.Def_WSubmissionThreeSumTernaryCodeSemantics
import Definitions.hex_d7.hex_e9.Def_WSubmissionThreeSumTernaryFrozenQueryStages
import Definitions.hex_48.hex_86.Def_WSubmissionThreeSumTernaryJointType
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/-! Physical map-group dispatch for one literal three-cell wanted row. -/
noncomputable section
namespace ThreeSum.LightTernaryWantedRowDispatch
open Light ThreeSum.LightSubsetAddress ThreeSum.TernaryJointType ThreeSum.TernaryBank
open ThreeSum.TernaryCodeSemantics ThreeSum.TernaryFrozenQueryStages ThreeSum.TernaryBankStageModel
open ThreeSum.LightTernaryNearPair
set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
variable {lim : Limits} {P : Program}

def sourceConfig (c : Config) (base stride tail group : ℕ) : Config :=
  {c with bv:=base+group*stride+tail}

def body (pPrepare : ℕ) : Stmt :=
  .set 46 (M (v 39 +' k 2)) ;;
  .set 47 (M (v 39 +' k 1)) ;;
  .call pPrepare [v 0,v 1,v 2,v 3,v 4,v 5,
    v 41 +' v 46 *' v 44 +' v 45,v 7,v 8,v 9,v 10,v 11,v 12,v 13,v 14,v 15,v 16,
    v 17,v 18,v 19,v 20,v 21,v 22,v 42 +' v 46 *' v 44 +' v 45,v 24,v 25,v 26,v 27,v 28,v 29,v 30,v 31,v 32,v 33,v 34,
    v 47,v 43 +' v 46 *' v 44,v 37,v 38] 48 ;;
  .store (v 40) (v 48)

def args {N : ℕ} (f g : Config) (Qstar : TritWord N)
    (out bankValues caps record dst fbase gbase hbase stride tail : ℕ) : List ℤ :=
  LightTernaryPreparedWanted.args out bankValues caps f g Qstar++
    [(record : ℤ),dst,fbase,gbase,hbase,stride,tail]

def time (t : ℕ) : ℕ :=t+500

/-- Dispatch executes a proved prepared-query call at the bank addresses read
from the actual row's map group, then stores its literal result. This lemma is
used with `LightTernaryPreparedWanted.meets` in the row-loop instantiation. -/
theorem meets {pMain pPrepare N out bankValues caps record dst fbase gbase hbase stride tail group d t : ℕ}
    (hmain : P[pMain]?=some (body pPrepare))
    (f g : Config) (Qstar Q : TritWord N) (μ : ℕ→ℤ) (value : ℤ)
    (hw : (lim.space : ℤ)≤lim.word) (hrecord : record+3≤lim.space) (hdst : dst<lim.space)
    (hreadGroup : μ (record+2)=(group : ℤ)) (hreadQ : μ (record+1)=(address Q : ℤ))
    (hgroupWord : (group : ℤ)≤lim.word) (hcodeWord : (address Q : ℤ)≤lim.word)
    (hstrideWord : (stride : ℤ)≤lim.word) (htailWord : (tail : ℤ)≤lim.word)
    (hmulWord : (group : ℤ)*(stride : ℤ)≤lim.word)
    (hfWord : (fbase : ℤ)+(group : ℤ)*(stride : ℤ)+(tail : ℤ)≤lim.word)
    (hgWord : (gbase : ℤ)+(group : ℤ)*(stride : ℤ)+(tail : ℤ)≤lim.word)
    (hhWord : (hbase : ℤ)+(group : ℤ)*(stride : ℤ)≤lim.word)
    (hD : LightTernaryPreparedWanted.D Q f.T=LightTernaryPreparedWanted.D Qstar f.T)
    (hvalue : |value|≤lim.word) (hd : d<lim.depth)
    (hquery : Meets lim P pPrepare (d+1)
      (LightTernaryPreparedWanted.args out (hbase+group*stride) caps
        (sourceConfig f fbase stride tail group) (sourceConfig g gbase stride tail group) Q)
      μ t (fun v ν => v=value ∧ Kept μ ν f.a)) :
    Meets lim P pMain d (args f g Qstar out bankValues caps record dst fbase gbase hbase stride tail)
      μ (time t) (fun _ ν => ∃ μ', Kept μ μ' f.a ∧ ν=Function.update μ' dst value) := by
  have ha2 : ((record : ℤ)+2).toNat=record+2 := by omega
  have ha1 : ((record : ℤ)+1).toNat=record+1 := by omega
  have hmulNonneg : 0≤(group : ℤ)*(stride : ℤ) := by positivity
  apply Meets.of_body hmain
  unfold body args time
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (group) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightTernaryPreparedWanted.args,LightTernaryWantedQuery.args, LightTernaryNearPair.args,ha2,hreadGroup] <;> first | omega | (ring_nf; omega)) | omega | (simp [LightTernaryPreparedWanted.args,LightTernaryWantedQuery.args, LightTernaryNearPair.args,ha2,hreadGroup] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, LightTernaryPreparedWanted.args,LightTernaryWantedQuery.args, LightTernaryNearPair.args,ha2,hreadGroup] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (address Q) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightTernaryPreparedWanted.args,LightTernaryWantedQuery.args, LightTernaryNearPair.args,ha1,hreadQ] <;> first | omega | (ring_nf; omega)) | omega | (simp [LightTernaryPreparedWanted.args,LightTernaryWantedQuery.args, LightTernaryNearPair.args,ha1,hreadQ] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, LightTernaryPreparedWanted.args,LightTernaryWantedQuery.args, LightTernaryNearPair.args,ha1,hreadQ] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (hquery _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (hquery) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightTernaryPreparedWanted.args,LightTernaryWantedQuery.args, LightTernaryNearPair.args,sourceConfig,hD] <;> first | omega | (ring_nf; omega)) | omega | (simp [LightTernaryPreparedWanted.args,LightTernaryWantedQuery.args, LightTernaryNearPair.args,sourceConfig,hD] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, LightTernaryPreparedWanted.args,LightTernaryWantedQuery.args, LightTernaryNearPair.args,sourceConfig,hD] <;> omega)
    on_goal -1 => (rintro result ν ⟨hout,hkeep⟩ <;> try with_unfolding_none refine Ends.skip ?_))
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.storeToThen (dst) (value) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hout,LightTernaryPreparedWanted.args,LightTernaryWantedQuery.args, LightTernaryNearPair.args] <;> first | omega | (ring_nf; omega)) | omega | (simp [hout,LightTernaryPreparedWanted.args,LightTernaryWantedQuery.args, LightTernaryNearPair.args] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, hout,LightTernaryPreparedWanted.args,LightTernaryWantedQuery.args, LightTernaryNearPair.args] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  exact ⟨ν,hkeep,rfl⟩

end ThreeSum.LightTernaryWantedRowDispatch
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


