-- Prove2me | Definitions.hex_27.hex_d8.Def_WSubmissionWeightedBankAssembly
-- name    : WSubmissionWeightedBankAssembly
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T08:20:53.42142+00:00
-- url     : https://prove2.me/theorems/27d87c77-aaa7-54c4-871c-852c0d606b89
-- title:
--   W module Submission.Weighted.BankAssembly
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_6a.hex_3a.Def_WSubmissionWeightedBankStages
import Definitions.hex_bb.hex_a9.Def_WSubmissionThreeSumLightTernaryProduct
import Definitions.hex_6a.hex_7b.Def_WSubmissionThreeSumApspLangRegions
import Definitions.hex_53.hex_1b.Def_WSubmissionThreeSumLightSubsetAddress
import Definitions.hex_50.hex_a4.Def_WSubmissionWeightedBankSweep
import Definitions.hex_e0.hex_b9.Def_WSubmissionThreeSumTernaryCodeSemantics
import Definitions.hex_d7.hex_e9.Def_WSubmissionThreeSumTernaryFrozenQueryStages
import Definitions.hex_48.hex_86.Def_WSubmissionThreeSumTernaryJointType
import Definitions.hex_b9.hex_89.Def_WSubmissionThreeSumTernaryQuery
import Definitions.hex_a4.hex_4a.Def_WSubmissionWeightedBankStageModel
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
/-
Adapted from proof-factory/3sum-bound, commit
8af82141280754b0c46d3dacb926426265da6f99. Apache-2.0.
Weighted-cache caller; ordinary homogeneous degree remains unchanged.
-/

/-! A closed seventeen-procedure program constructs both forward source banks,
their point product, and every partial inverse product bank. -/
namespace ThreeSum.LightWeightedBankAssembly
open Light ThreeSum.LightSubsetAddress ThreeSum.TernaryJointType ThreeSum.WeightedBankStageModel
open ThreeSum.TernaryCodeSemantics ThreeSum.TernaryQuery ThreeSum.TernaryFrozenQueryStages
open ThreeSum.LightWeightedBankSweep
set_option maxHeartbeats 6000000
variable {lim : Limits}

def body : Stmt :=
  .call 1 [v 0,v 1,v 2,v 3,v 4,v 5,v 6] 9 ;;
  .call 1 [v 0,v 1,v 2,v 3,v 4,v 5,v 7] 9 ;;
  .call 16 [v 6 +' v 0 *' v 2,v 7 +' v 0 *' v 2,v 8,v 2] 9 ;;
  .call 11 [v 0,v 1,v 2,v 3,v 4,v 5,v 8] 9

def program : Program := [body,
  LightWeightedBankSweep.body 2,
  LightWeightedBankCoordinate.body 3 7,
  LightTernaryMetadata.body 4 5 6,
  LightTernaryCodes.zeroBody 6,
  LightTernaryCodes.digitBody 6,
  LightMaskErase.body 6,
  LightTernaryPass.body 8,
  LightTernaryLookup.body 9 10,
  LightBandLookup.searchBody 9,
  LightTernaryCell.zetaBody,
  LightWeightedBankSweep.body 12,
  LightWeightedBankCoordinate.body 3 13,
  LightTernaryInversePass.body 14,
  LightTernaryLookup.body 9 15,
  LightTernaryCell.inverseBody,
  LightTernaryProduct.body]

@[simp] theorem program_length : program.length=17 := rfl

def product {N : ℕ} (F G : TritWord N→ℤ) (R : TritWord N) : ℤ :=
  forwardStage N F R*forwardStage N G R

def valueBound (N V : ℕ) : ℕ :=(4^N*V)*(4^N*V)

theorem product_abs {N : ℕ} (F G : TritWord N→ℤ) (V : ℕ)
    (hF : ∀ R, |F R|≤(V : ℤ)) (hG : ∀ R, |G R|≤(V : ℤ)) (R : TritWord N) :
    |product F G R|≤(valueBound N V : ℤ) := by
  rw [product,abs_mul]
  have h1 := LightWeightedBankStages.forward_bound N le_rfl F V hF R
  have h2 := LightWeightedBankStages.forward_bound N le_rfl G V hG R
  simpa [valueBound,Nat.cast_mul] using mul_le_mul h1 h2 (abs_nonneg _) (by positivity)

def time (N L n : ℕ) : ℕ :=3*LightWeightedBankSweep.time N L n+LightTernaryProduct.time n+300

def Preserved (μ μ' : ℕ→ℤ) (keyBase n fbase gbase hbase N : ℕ) : Prop :=
  ∀ x, (x<keyBase ∨ keyBase+4*n≤x) →
    (x<fbase+n ∨ fbase+(N+1)*n≤x) →
    (x<gbase+n ∨ gbase+(N+1)*n≤x) →
    (x<hbase ∨ hbase+(N+1)*n≤x) → μ' x=μ x

theorem meets {N T n a powers L keyBase fbase gbase hbase d V : ℕ}
    (E : Enumeration N T n) (F G : TritWord N→ℤ) (μ : ℕ→ℤ)
    (hw : (lim.space : ℤ)≤lim.word)
    (ha : a+n≤keyBase) (hmeta : keyBase+4*n≤powers)
    (hpows : powers+(2*N+1)≤fbase)
    (hfg : fbase+(N+1)*n≤gbase) (hgh : gbase+(N+1)*n≤hbase)
    (hspace : hbase+(N+1)*n≤lim.space)
    (hword : ((n+2^(2*N+1)+16 : ℕ) : ℤ)≤lim.word)
    (hNword : 2*(N : ℤ)+3≤lim.word)
    (hcodes : ∀ j<n, μ (a+j)=(address (E.word j) : ℤ))
    (hsourceF : ∀ j<n, μ (fbase+j)=F (E.word j))
    (hsourceG : ∀ j<n, μ (gbase+j)=G (E.word j))
    (hpowers : Powers μ powers (2*N))
    (hsorted : ∀ j k, j<k → k<n → address (E.word j)<address (E.word k))
    (hF : ∀ R, |F R|≤(V : ℤ)) (hG : ∀ R, |G R|≤(V : ℤ))
    (hforwardWord : 4*((4^N*V : ℕ) : ℤ)+3≤lim.word)
    (hproductWord : (valueBound N V : ℤ)≤lim.word)
    (hinverseWord : 4*((4^N*valueBound N V : ℕ) : ℤ)+3≤lim.word)
    (hL : L≤2*N) (hn : n<2^L) (hd : d+2*N+L+6≤lim.depth) :
    Meets lim program 0 d [N,a,n,powers,L,keyBase,fbase,gbase,hbase] μ (time N L n)
      (fun _ μ' => Stages E (fun s => forwardStage s F) fbase N μ' ∧
        Stages E (fun s => forwardStage s G) gbase N μ' ∧
        Stages E (fun s => stageValue s (product F G)) hbase N μ' ∧
        Preserved μ μ' keyBase n fbase gbase hbase N ∧ Powers μ' powers (2*N)) := by
  have hstageLength : (N+1)*n=N*n+n := by ring
  have hfg' : fbase+N*n+n≤gbase := by nlinarith only [hfg]
  have hgh' : gbase+N*n+n≤hbase := by nlinarith only [hgh]
  have hspace' : hbase+N*n+n≤lim.space := by nlinarith only [hspace]
  have hfn : fbase+n≤gbase := by omega
  have hgn : gbase+n≤hbase := by omega
  have hhn : hbase+n≤lim.space := by omega
  have hcf := LightWeightedBankStages.zeta_meets (P := program) (pMain := 1) (pCoord := 2)
    (pMeta := 3) (pZero := 4) (pDigit := 5) (pErase := 6) (pPass := 7)
    (pCell := 8) (pSearch := 9) (pValue := 10) (d := d+1)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    E F μ hw ha hmeta hpows (by omega) hword hNword hcodes hsourceF hpowers hsorted
    hF hforwardWord hL hn (by omega)
  apply Meets.of_body (show program[0]?=some body from rfl)
  unfold body time
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (hcf _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (hcf) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightWeightedBankSweep.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [LightWeightedBankSweep.time] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, LightWeightedBankSweep.time] <;> omega)
    on_goal -1 => (rintro rf μf ⟨hstF,hkeepF,hpowF⟩ <;> try with_unfolding_none refine Ends.skip ?_))
  have hcodesF : ∀ j<n, μf (a+j)=(address (E.word j) : ℤ) := by
    intro j hj
    exact (hkeepF _ (Or.inl (by omega)) (Or.inl (by omega))).trans (hcodes j hj)
  have hsourceGf : ∀ j<n, μf (gbase+j)=G (E.word j) := by
    intro j hj
    exact (hkeepF _ (Or.inr (by omega)) (Or.inr (by omega))).trans (hsourceG j hj)
  have hcg := LightWeightedBankStages.zeta_meets (P := program) (pMain := 1) (pCoord := 2)
    (pMeta := 3) (pZero := 4) (pDigit := 5) (pErase := 6) (pPass := 7)
    (pCell := 8) (pSearch := 9) (pValue := 10) (d := d+1)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    E G μf hw ha hmeta (by omega) (by omega) hword hNword hcodesF hsourceGf hpowF hsorted
    hG hforwardWord hL hn (by omega)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (hcg _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (hcg) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightWeightedBankSweep.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [LightWeightedBankSweep.time] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, LightWeightedBankSweep.time] <;> omega)
    on_goal -1 => (rintro rg μg ⟨hstG,hkeepG,hpowG⟩ <;> try with_unfolding_none refine Ends.skip ?_))
  have hstFg : Stages E (fun s => forwardStage s F) fbase N μg := by
    intro s hs j hj
    have hm := Nat.mul_le_mul_right n hs
    exact (hkeepG _ (Or.inr (by omega)) (Or.inl (by omega))).trans (hstF s hs j hj)
  have hcp := LightTernaryProduct.meets (P := program) (p := 16) (d := d+1)
    (a := fbase+N*n) (b := gbase+N*n) (dst := hbase) (n := n)
    (U := 4^N*V) (V := 4^N*V) rfl μg hw
    (by omega) (by omega) hhn
    (Or.inr (Or.inl (by omega))) (Or.inr (Or.inl (by omega)))
    (fun j hj => by rw [hstFg N le_rfl j hj]; exact LightWeightedBankStages.forward_bound N le_rfl F V hF _)
    (fun j hj => by rw [hstG N le_rfl j hj]; exact LightWeightedBankStages.forward_bound N le_rfl G V hG _)
    (by simpa [valueBound,Nat.cast_mul] using hproductWord)
  have hnm : ((N : ℤ)*(n : ℤ))≤lim.word := by
    have : N*n≤lim.space := by omega
    exact (by exact_mod_cast this : (N : ℤ)*(n : ℤ)≤(lim.space : ℤ)).trans hw
  have hfaddr : (fbase : ℤ)+(N : ℤ)*(n : ℤ)≤lim.word := by
    have : fbase+N*n≤lim.space := by omega
    exact (by exact_mod_cast this : (fbase : ℤ)+(N : ℤ)*(n : ℤ)≤(lim.space : ℤ)).trans hw
  have hgaddr : (gbase : ℤ)+(N : ℤ)*(n : ℤ)≤lim.word := by
    have : gbase+N*n≤lim.space := by omega
    exact (by exact_mod_cast this : (gbase : ℤ)+(N : ℤ)*(n : ℤ)≤(lim.space : ℤ)).trans hw
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (hcp _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (hcp) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightTernaryProduct.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [LightTernaryProduct.time] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, LightTernaryProduct.time] <;> omega)
    on_goal -1 => (rintro rp μp ⟨hstP,hkeepP⟩ <;> try with_unfolding_none refine Ends.skip ?_))
  have hcodesP : ∀ j<n, μp (a+j)=(address (E.word j) : ℤ) := by
    intro j hj
    exact (hkeepP _ (Or.inl (by omega))).trans
      ((hkeepG _ (Or.inl (by omega)) (Or.inl (by omega))).trans (hcodesF j hj))
  have hpowP : Powers μp powers (2*N) := by
    intro j hj
    exact (hkeepP _ (Or.inl (by omega))).trans (hpowG j hj)
  have hsourceH : ∀ j<n, μp (hbase+j)=product F G (E.word j) := by
    intro j hj
    rw [hstP j hj,hstFg N le_rfl j hj,hstG N le_rfl j hj]
    rfl
  have hci := LightWeightedBankStages.inverse_meets (P := program) (pMain := 11) (pCoord := 12)
    (pMeta := 3) (pZero := 4) (pDigit := 5) (pErase := 6) (pPass := 13)
    (pCell := 14) (pSearch := 9) (pValue := 15) (d := d+1)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    E (product F G) μp hw ha hmeta (by omega) hspace hword hNword hcodesP hsourceH hpowP hsorted
    (product_abs F G V hF hG) hinverseWord hL hn (by omega)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (hci _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (hci) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightWeightedBankSweep.time,LightTernaryProduct.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [LightWeightedBankSweep.time,LightTernaryProduct.time] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, LightWeightedBankSweep.time,LightTernaryProduct.time] <;> omega)
    on_goal -1 => (rintro ri μi ⟨hstH,hkeepI,hpowI⟩ <;> try with_unfolding_none refine Ends.skip ?_))
  refine ⟨?_,?_,hstH,?_,hpowI⟩
  · intro s hs j hj
    have hm := Nat.mul_le_mul_right n hs
    exact (hkeepI _ (Or.inr (by omega)) (Or.inl (by omega))).trans
      ((hkeepP _ (Or.inl (by omega))).trans (hstFg s hs j hj))
  · intro s hs j hj
    have hm := Nat.mul_le_mul_right n hs
    exact (hkeepI _ (Or.inr (by omega)) (Or.inl (by omega))).trans
      ((hkeepP _ (Or.inl (by omega))).trans (hstG s hs j hj))
  · intro x hxMeta hxF hxG hxH
    have hxI : x<hbase+n ∨ hbase+(N+1)*n≤x := by rcases hxH with h|h; exact Or.inl (by omega); exact Or.inr h
    have hxP : x<hbase ∨ hbase+n≤x := by rcases hxH with h|h; exact Or.inl h; exact Or.inr (by omega)
    exact (hkeepI x hxMeta hxI).trans ((hkeepP x hxP).trans
      ((hkeepG x hxMeta hxG).trans (hkeepF x hxMeta hxF)))

end ThreeSum.LightWeightedBankAssembly
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


