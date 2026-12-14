-- Prove2me | Definitions.hex_5f.hex_f7.Def_WSubmissionWeightedGroupBankStep
-- name    : WSubmissionWeightedGroupBankStep
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T08:22:44.421313+00:00
-- url     : https://prove2.me/theorems/5ff76e89-c840-552c-9981-532dc74b5af4
-- title:
--   W module Submission.Weighted.GroupBankStep
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_9e.hex_62.Def_WSubmissionWeightedBankResources
import Definitions.hex_6a.hex_7b.Def_WSubmissionThreeSumApspLangRegions
import Definitions.hex_53.hex_1b.Def_WSubmissionThreeSumLightSubsetAddress
import Definitions.hex_50.hex_a4.Def_WSubmissionWeightedBankSweep
import Definitions.hex_e0.hex_b9.Def_WSubmissionThreeSumTernaryCodeSemantics
import Definitions.hex_d7.hex_e9.Def_WSubmissionThreeSumTernaryFrozenQueryStages
import Definitions.hex_48.hex_86.Def_WSubmissionThreeSumTernaryJointType
import Definitions.hex_a4.hex_4a.Def_WSubmissionWeightedBankStageModel
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
/-
Adapted from proof-factory/3sum-bound, commit
8af82141280754b0c46d3dacb926426265da6f99. Apache-2.0.
Weighted-cache caller; ordinary homogeneous degree remains unchanged.
-/

/-! Actual source-group stage-0 copies followed by the closed bank assembler. -/
namespace ThreeSum.LightWeightedGroupBankStep
open Light ThreeSum.LightSubsetAddress ThreeSum.TernaryJointType ThreeSum.WeightedBankStageModel
open ThreeSum.TernaryCodeSemantics ThreeSum.TernaryFrozenQueryStages ThreeSum.LightWeightedBankSweep
set_option maxHeartbeats 5000000
variable {lim : Limits}

def body (pCopy : ℕ) : Stmt :=
  .call pCopy [v 6,v 8,v 2] 11 ;;
  .call pCopy [v 7,v 9,v 2] 11 ;;
  .call 0 [v 0,v 1,v 2,v 3,v 4,v 5,v 8,v 9,v 10] 11

def time (N L n : ℕ) : ℕ :=2*copyTime n+LightWeightedBankAssembly.time N L n+200

def Preserved (μ μ' : ℕ→ℤ) (keyBase n fbase gbase hbase N : ℕ) : Prop :=
  ∀ x, (x<keyBase ∨ keyBase+4*n≤x) →
    (x<fbase ∨ fbase+(N+1)*n≤x) →
    (x<gbase ∨ gbase+(N+1)*n≤x) →
    (x<hbase ∨ hbase+(N+1)*n≤x) → μ' x=μ x

theorem meets {tail : Program} {pMain pCopy N T n a powers L keyBase fsource gsource fbase gbase hbase d V : ℕ}
    (hmain : (LightWeightedBankAssembly.program++tail)[pMain]?=some (body pCopy))
    (hcopy : (LightWeightedBankAssembly.program++tail)[pCopy]?=some copyBody)
    (E : Enumeration N T n) (F G : TritWord N→ℤ) (μ : ℕ→ℤ)
    (hw : (lim.space : ℤ)≤lim.word)
    (ha : a+n≤keyBase) (hfs : fsource+n≤keyBase) (hgs : gsource+n≤keyBase)
    (hmeta : keyBase+4*n≤powers) (hpows : powers+(2*N+1)≤fbase)
    (hfg : fbase+(N+1)*n≤gbase) (hgh : gbase+(N+1)*n≤hbase)
    (hspace : hbase+(N+1)*n≤lim.space)
    (hword : ((n+2^(2*N+1)+16 : ℕ) : ℤ)≤lim.word)
    (hNword : 2*(N : ℤ)+3≤lim.word)
    (hcodes : ∀ j<n, μ (a+j)=(address (E.word j) : ℤ))
    (hsourceF : ∀ j<n, μ (fsource+j)=F (E.word j))
    (hsourceG : ∀ j<n, μ (gsource+j)=G (E.word j))
    (hpowers : Powers μ powers (2*N))
    (hsorted : ∀ j k, j<k → k<n → address (E.word j)<address (E.word k))
    (hF : ∀ R, |F R|≤(V : ℤ)) (hG : ∀ R, |G R|≤(V : ℤ))
    (hforwardWord : 4*((4^N*V : ℕ) : ℤ)+3≤lim.word)
    (hproductWord : (LightWeightedBankAssembly.valueBound N V : ℤ)≤lim.word)
    (hinverseWord : 4*((4^N*LightWeightedBankAssembly.valueBound N V : ℕ) : ℤ)+3≤lim.word)
    (hL : L≤2*N) (hn : n<2^L) (hd : d+2*N+L+7≤lim.depth) :
    Meets lim (LightWeightedBankAssembly.program++tail) pMain d
      [N,a,n,powers,L,keyBase,fsource,gsource,fbase,gbase,hbase] μ (time N L n)
      (fun _ μ' => Stages E (fun s => forwardStage s F) fbase N μ' ∧
        Stages E (fun s => forwardStage s G) gbase N μ' ∧
        Stages E (fun s => stageValue s (LightWeightedBankAssembly.product F G)) hbase N μ' ∧
        Preserved μ μ' keyBase n fbase gbase hbase N ∧ Powers μ' powers (2*N)) := by
  have hstep : (N+1)*n=N*n+n := by ring
  have hfn : fbase+n≤gbase := by omega
  have hgn : gbase+n≤hbase := by omega
  have hhn : hbase+n≤lim.space := by omega
  apply Meets.of_body hmain
  unfold body time
  have hcf := copy_meets (d := d+1) (μ := μ) (src := fsource) (dst := fbase) (n := n)
    hcopy hw (by omega) (by omega) (Or.inl (by omega))
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (hcf _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (hcf) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, copyTime] <;> first | omega | (ring_nf; omega)) | omega | (simp [copyTime] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, copyTime] <;> omega)
    on_goal -1 => (rintro rf μf ⟨houtF,hkeepF⟩ <;> try with_unfolding_none refine Ends.skip ?_))
  have hcg := copy_meets (d := d+1) (μ := μf) (src := gsource) (dst := gbase) (n := n)
    hcopy hw (by omega) (by omega) (Or.inl (by omega))
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (hcg _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (hcg) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, copyTime] <;> first | omega | (ring_nf; omega)) | omega | (simp [copyTime] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, copyTime] <;> omega)
    on_goal -1 => (rintro rg μg ⟨houtG,hkeepG⟩ <;> try with_unfolding_none refine Ends.skip ?_))
  have hcodesG : ∀ j<n, μg (a+j)=(address (E.word j) : ℤ) := by
    intro j hj
    exact (hkeepG _ (Or.inl (by omega))).trans ((hkeepF _ (Or.inl (by omega))).trans (hcodes j hj))
  have hpowG : Powers μg powers (2*N) := by
    intro j hj
    exact (hkeepG _ (Or.inl (by omega))).trans ((hkeepF _ (Or.inl (by omega))).trans (hpowers j hj))
  have hsF : ∀ j<n, μg (fbase+j)=F (E.word j) := by
    intro j hj
    exact (hkeepG _ (Or.inl (by omega))).trans ((houtF j hj).trans (hsourceF j hj))
  have hsG : ∀ j<n, μg (gbase+j)=G (E.word j) := by
    intro j hj
    exact (houtG j hj).trans ((hkeepF _ (Or.inl (by omega))).trans (hsourceG j hj))
  have hc := (LightWeightedBankAssembly.meets (d := d+1)
    E F G μg hw ha hmeta hpows hfg hgh hspace hword hNword hcodesG hsF hsG hpowG hsorted
    hF hG hforwardWord hproductWord hinverseWord hL hn (by omega)).append tail
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (hc _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (hc) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightWeightedBankAssembly.time,copyTime] <;> first | omega | (ring_nf; omega)) | omega | (simp [LightWeightedBankAssembly.time,copyTime] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, LightWeightedBankAssembly.time,copyTime] <;> omega)
    on_goal -1 => (rintro r μ' ⟨hF',hG',hH',hkeep,hpow⟩ <;> try with_unfolding_none refine Ends.skip ?_))
  refine ⟨hF',hG',hH',?_,hpow⟩
  intro x hm hf hg hh
  have hf' : x<fbase+n ∨ fbase+(N+1)*n≤x := by omega
  have hg' : x<gbase+n ∨ gbase+(N+1)*n≤x := by omega
  have hfc : x<fbase ∨ fbase+n≤x := by omega
  have hgc : x<gbase ∨ gbase+n≤x := by omega
  exact (hkeep x hm hf' hg' hh).trans ((hkeepG x hgc).trans (hkeepF x hfc))

def program : Program :=LightWeightedBankAssembly.program++[body 18,copyBody]

theorem program_length : program.length=19 := by rfl

end ThreeSum.LightWeightedGroupBankStep
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


