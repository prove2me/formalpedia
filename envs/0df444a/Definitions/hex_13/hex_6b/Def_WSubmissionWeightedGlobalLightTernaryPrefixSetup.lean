-- Prove2me | Definitions.hex_13.hex_6b.Def_WSubmissionWeightedGlobalLightTernaryPrefixSetup
-- name    : WSubmissionWeightedGlobalLightTernaryPrefixSetup
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T12:50:01.984862+00:00
-- url     : https://prove2.me/theorems/136b071c-5ed2-5fc7-a21e-16b6bff65d4b
-- title:
--   W module Submission.Weighted.Global.LightTernaryPrefixSetup
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_1e.hex_ae.Def_WSubmissionWeightedGlobalBank
import Definitions.hex_9d.hex_4c.Def_WSubmissionWeightedEnumerationSetup
import Definitions.hex_df.hex_5a.Def_WSubmissionThreeSumLightNatPower
import Definitions.hex_ca.hex_55.Def_WSubmissionWeightedBankCanonical
import Definitions.hex_96.hex_c2.Def_WSubmissionWeightedGlobalDimensionBounds
import Definitions.hex_ba.hex_ac.Def_WSubmissionThreeSumApspLangTactics
import Definitions.hex_6a.hex_7b.Def_WSubmissionThreeSumApspLangRegions
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
/-
Adapted from proof-factory/3sum-bound, commit
8af82141280754b0c46d3dacb926426265da6f99. Apache-2.0.
Global caller migration for weighted caches and the new rational type.
This source is a proof obligation until it has passed Lean checking.
-/

/-! Runtime prefix dimensions, paid occurrence-vector count, and actual compact
bank enumeration. The eight-word header is written by this program. -/
namespace ThreeSum.LightWeightedGlobalPrefixSetup
open Light LightSubsetAddress WeightedAddresses WeightedBankEnumeration
open WeightedGlobalLocalParameters WeightedGlobalDimensionBounds
set_option maxHeartbeats 6000000
set_option maxRecDepth 18000

def N (m j : ℕ) : ℕ := 600000000000000000000*(j*m)
def T (m j : ℕ) : ℕ := 208583773991487092479797000000000000000000000*(j*m)
def nb (m j : ℕ) : ℕ := (codes (N m j) (T m j)).length

def header (m j F bank work : ℕ) : List ℤ :=
  [N m j,T m j,2*N m j,(F^j:ℕ),nb m j,bank,work,j]

def body (pPower pSetup : ℕ) : Stmt :=
  .set 6 (v 0 *' v 1) ;;
  .set 7 (k 600000000000000000000 *' v 6) ;;
  .set 8 (k 208583773991487092479797000000000000000000000 *' v 6) ;;
  .set 9 (k 2 *' v 7) ;;
  .call pPower [v 2,v 0] 10 ;;
  .call pSetup [v 7,v 8,v 4,v 5] 11 ;;
  .store (v 3) (v 7) ;;
  .store (v 3 +' k 1) (v 8) ;;
  .store (v 3 +' k 2) (v 9) ;;
  .store (v 3 +' k 3) (v 10) ;;
  .store (v 3 +' k 4) (v 11) ;;
  .store (v 3 +' k 5) (v 4) ;;
  .store (v 3 +' k 6) (v 5) ;;
  .store (v 3 +' k 7) (v 0) ;;
  .set 0 (v 3)

def word (m j F : ℕ) : ℕ :=
  208583773991487092479797000000000000000000000+3413539902549447179746664*N m j+j+m+F+(F+1)^(j+1)+4^(N m j+1)+3413539902549447179746924
def time (m j : ℕ) : ℕ := LightNatPower.time j+LightWeightedEnumerationSetup.time (N m j) (T m j)+500

theorem dimensions (m j : ℕ) :
    N m j=fixedLength (j*m) ∧ T m j=bankCut m j ∧ T m j≤ 3413539902549447179746664*N m j := by
  unfold N T fixedLength bankCut
  constructor
  · rfl
  constructor
  · ring
  · omega

theorem nb_eq_bankSize (m j : ℕ) : nb m j=bankSize m j :=by
  unfold nb bankSize
  rw [codes_length_eq_bank_card]
  rw [(dimensions m j).1,(dimensions m j).2.1]

variable {lim : Limits} {P : Program}

theorem meets {pMain pPower pSetup pPowers pEnum m j F dst bank work d : ℕ}
    (hmain : P[pMain]?=some (body pPower pSetup))
    (hpower : P[pPower]?=some LightNatPower.body)
    (hsetup : P[pSetup]?=some (LightWeightedEnumerationSetup.body pPowers pEnum))
    (hpowers : P[pPowers]?=some powTableBody)
    (henum : P[pEnum]?=some (LightCacheEnumeration.body pEnum))
    (μ : ℕ→ ℤ) (hw : (lim.space:ℤ)≤ lim.word)
    (hbank : bank+nb m j≤ work) (hwork : work+(2*N m j+1)≤ dst)
    (hspace : dst+8≤ lim.space) (hword : (word m j F:ℤ)≤ lim.word)
    (hd : d+N m j+3≤ lim.depth) :
    Meets lim P pMain d [j,m,F,dst,bank,work] μ (time m j)
      (fun r ν=>r=(dst:ℤ) ∧ Seg ν dst (header m j F bank work) ∧
        Seg ν bank ((codes (N m j) (T m j)).map (fun (c:ℕ)=>(c:ℤ))) ∧
        Powers ν work (2*N m j) ∧ Kept μ ν bank) := by
  have h4nonneg : (0:ℤ)≤ (4:ℤ)^(N m j) := by positivity
  have hbudget (x : ℕ) (hx : x≤ word m j F) : (x:ℤ)≤ lim.word :=
    (Int.ofNat_le.mpr hx).trans hword
  have hN:= hbudget (2*N m j) (by unfold word; generalize 4^(N m j+1)=q; omega)
  have hJ:= hbudget j (by unfold word; generalize 4^(N m j+1)=q; omega)
  have hM:= hbudget m (by unfold word; generalize 4^(N m j+1)=q; omega)
  have hF:= hbudget F (by unfold word; generalize 4^(N m j+1)=q; omega)
  have hconstant:= hbudget 600000000000000000000 (by unfold word; generalize 4^(N m j+1)=q; omega)
  have hconstantT := hbudget 208583773991487092479797000000000000000000000 (by unfold word; generalize 4^(N m j+1)=q; omega)
  have hprod : j*m≤ N m j := by unfold N; omega
  have hjm:= hbudget (j*m) (by unfold word; generalize 4^(N m j+1)=q; omega)
  have hcut:= (dimensions m j).2.2
  have hT:= hbudget (T m j) (by unfold word; generalize 4^(N m j+1)=q; omega)
  have hbig:= hbudget ((F+1)^(j+1)) (by unfold word; generalize 4^(N m j+1)=q; omega)
  have hcontrol := hbudget (3413539902549447179746664*N m j+3413539902549447179746924) (by unfold word; generalize 4^(N m j+1)=q; omega)
  have hmask:= hbudget (4^(N m j+1)) (by unfold word; generalize 4^(N m j+1)=q; omega)
  have hpbound : F^j≤ (F+1)^(j+1) :=
    (Nat.pow_le_pow_left (Nat.le_succ _) j).trans
      (Nat.pow_le_pow_right (by omega) (by omega))
  have hgroups:= hbudget (F^j) (by unfold word; generalize 4^(N m j+1)=q; omega)
  have hdW : (dst:ℤ)≤ lim.word := (Int.ofNat_le.mpr (by omega : dst≤ lim.space)).trans hw
  have hbW : (bank:ℤ)≤ lim.word := (Int.ofNat_le.mpr (by omega : bank≤ lim.space)).trans hw
  have hwW : (work:ℤ)≤ lim.word := (Int.ofNat_le.mpr (by omega : work≤ lim.space)).trans hw
  have hpm : (j:ℤ)*(m:ℤ)≤ lim.word := by simpa using hjm
  have hNN : (600000000000000000000:ℤ)*((j:ℤ)*(m:ℤ))≤ lim.word := by
    have hh:= hbudget (N m j) (by unfold word; generalize 4^(N m j+1)=q; omega)
    simpa [N,mul_assoc] using hh
  have hTT : (208583773991487092479797000000000000000000000:ℤ)*((j:ℤ)*(m:ℤ))≤ lim.word := by
    simpa [T,mul_assoc] using hT
  have hNP : LightNatPower.time j+LightWeightedEnumerationSetup.time (N m j) (T m j)+500=time m j:= rfl
  apply Meets.of_body hmain
  unfold body time
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (j*m:ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightNatPower.time,LightWeightedEnumerationSetup.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [LightNatPower.time,LightWeightedEnumerationSetup.time] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, LightNatPower.time,LightWeightedEnumerationSetup.time] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (N m j:ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, N,mul_assoc,LightNatPower.time,LightWeightedEnumerationSetup.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [N,mul_assoc,LightNatPower.time,LightWeightedEnumerationSetup.time] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, N,mul_assoc,LightNatPower.time,LightWeightedEnumerationSetup.time] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (T m j:ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, T,mul_assoc,LightNatPower.time,LightWeightedEnumerationSetup.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [T,mul_assoc,LightNatPower.time,LightWeightedEnumerationSetup.time] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, T,mul_assoc,LightNatPower.time,LightWeightedEnumerationSetup.time] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (2*N m j:ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightNatPower.time,LightWeightedEnumerationSetup.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [LightNatPower.time,LightWeightedEnumerationSetup.time] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, LightNatPower.time,LightWeightedEnumerationSetup.time] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (LightNatPower.bounded_meets (d:= d+1) hpower μ hJ hbig _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (LightNatPower.bounded_meets (d:= d+1) hpower μ hJ hbig) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightNatPower.time,LightWeightedEnumerationSetup.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [LightNatPower.time,LightWeightedEnumerationSetup.time] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, LightNatPower.time,LightWeightedEnumerationSetup.time] <;> omega)
    on_goal -1 => (rintro rr ξ ⟨hr,hξ⟩ <;> try with_unfolding_none refine Ends.skip ?_))
  subst ξ
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (LightWeightedEnumerationSetup.meets (d:= d+1) hsetup hpowers henum hw (by omega) hmask hcontrol hcut hbank (by omega) _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (LightWeightedEnumerationSetup.meets (d:= d+1) hsetup hpowers henum hw (by omega) hmask hcontrol hcut hbank (by omega)) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightNatPower.time,LightWeightedEnumerationSetup.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [LightNatPower.time,LightWeightedEnumerationSetup.time] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, LightNatPower.time,LightWeightedEnumerationSetup.time] <;> omega)
    on_goal -1 => (rintro bb ν ⟨hbb,hseg,hpow,hkeep⟩ <;> try with_unfolding_none refine Ends.skip ?_))
  have hnbW : (nb m j:ℤ)≤ lim.word := by
    have hs : nb m j≤ lim.space := by omega
    exact (Int.ofNat_le.mpr hs).trans hw
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.storeToThen (dst) (N m j) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightNatPower.time,LightWeightedEnumerationSetup.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [LightNatPower.time,LightWeightedEnumerationSetup.time] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, LightNatPower.time,LightWeightedEnumerationSetup.time] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.storeToThen (dst+1) (T m j) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightNatPower.time,LightWeightedEnumerationSetup.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [LightNatPower.time,LightWeightedEnumerationSetup.time] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, LightNatPower.time,LightWeightedEnumerationSetup.time] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.storeToThen (dst+2) (2*N m j) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightNatPower.time,LightWeightedEnumerationSetup.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [LightNatPower.time,LightWeightedEnumerationSetup.time] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, LightNatPower.time,LightWeightedEnumerationSetup.time] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.storeToThen (dst+3) (F^j) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hr,LightNatPower.time,LightWeightedEnumerationSetup.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [hr,LightNatPower.time,LightWeightedEnumerationSetup.time] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, hr,LightNatPower.time,LightWeightedEnumerationSetup.time] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.storeToThen (dst+4) (nb m j) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, nb,hbb,LightNatPower.time,LightWeightedEnumerationSetup.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [nb,hbb,LightNatPower.time,LightWeightedEnumerationSetup.time] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, nb,hbb,LightNatPower.time,LightWeightedEnumerationSetup.time] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.storeToThen (dst+5) (bank) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightNatPower.time,LightWeightedEnumerationSetup.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [LightNatPower.time,LightWeightedEnumerationSetup.time] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, LightNatPower.time,LightWeightedEnumerationSetup.time] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.storeToThen (dst+6) (work) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightNatPower.time,LightWeightedEnumerationSetup.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [LightNatPower.time,LightWeightedEnumerationSetup.time] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, LightNatPower.time,LightWeightedEnumerationSetup.time] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.storeToThen (dst+7) (j) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightNatPower.time,LightWeightedEnumerationSetup.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [LightNatPower.time,LightWeightedEnumerationSetup.time] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, LightNatPower.time,LightWeightedEnumerationSetup.time] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (dst:ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightNatPower.time,LightWeightedEnumerationSetup.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [LightNatPower.time,LightWeightedEnumerationSetup.time] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, LightNatPower.time,LightWeightedEnumerationSetup.time] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  refine ⟨rfl,?_,?_,?_,?_⟩
  · simp [header,seg_cons,Nat.add_assoc]
  · intro i hi
    have hs:= hseg i hi
    simp only [List.length_map] at hi
    dsimp [nb] at hbank
    simp only [Function.update_of_ne (by omega : bank+i≠ dst+7),
      Function.update_of_ne (by omega : bank+i≠ dst+6),Function.update_of_ne (by omega : bank+i≠ dst+5),
      Function.update_of_ne (by omega : bank+i≠ dst+4),Function.update_of_ne (by omega : bank+i≠ dst+3),
      Function.update_of_ne (by omega : bank+i≠ dst+2),Function.update_of_ne (by omega : bank+i≠ dst+1),
      Function.update_of_ne (by omega : bank+i≠ dst)]
    exact hs
  · intro i hi
    simp only [Function.update_of_ne (by omega : work+i≠ dst+7),
      Function.update_of_ne (by omega : work+i≠ dst+6),Function.update_of_ne (by omega : work+i≠ dst+5),
      Function.update_of_ne (by omega : work+i≠ dst+4),Function.update_of_ne (by omega : work+i≠ dst+3),
      Function.update_of_ne (by omega : work+i≠ dst+2),Function.update_of_ne (by omega : work+i≠ dst+1),
      Function.update_of_ne (by omega : work+i≠ dst)]
    exact hpow i hi
  · intro a ha
    have hh:= (hkeep a ⟨by omega,Or.inl ha⟩)
    simp only [Function.update_of_ne (by omega : a≠ dst+7),
      Function.update_of_ne (by omega : a≠ dst+6),Function.update_of_ne (by omega : a≠ dst+5),
      Function.update_of_ne (by omega : a≠ dst+4),Function.update_of_ne (by omega : a≠ dst+3),
      Function.update_of_ne (by omega : a≠ dst+2),Function.update_of_ne (by omega : a≠ dst+1),
      Function.update_of_ne (by omega : a≠ dst)]
    exact hh

def program : Program := [body 1 2,LightNatPower.body,LightWeightedEnumerationSetup.body 3 4,
  powTableBody,LightCacheEnumeration.body 4]

theorem program_meets {m j F dst bank work d : ℕ} (μ : ℕ→ ℤ)
    (hw : (lim.space:ℤ)≤ lim.word) (hbank : bank+nb m j≤ work)
    (hwork : work+(2*N m j+1)≤ dst) (hspace : dst+8≤ lim.space)
    (hword : (word m j F:ℤ)≤ lim.word) (hd : d+N m j+3≤ lim.depth) :
    Meets lim program 0 d [j,m,F,dst,bank,work] μ (time m j)
      (fun r ν=>r=(dst:ℤ) ∧ Seg ν dst (header m j F bank work) ∧
        Seg ν bank ((codes (N m j) (T m j)).map (fun (c:ℕ)=>(c:ℤ))) ∧
        Powers ν work (2*N m j) ∧ Kept μ ν bank) :=
  meets rfl rfl rfl rfl rfl μ hw hbank hwork hspace hword hd

theorem time_bound (m j : ℕ) :
    time m j≤ 600*(N m j+1)*(nb m j+1)+20*j+600 := by
  have hh:= LightWeightedEnumerationSetup.time_bound (N m j) (T m j)
  unfold time LightNatPower.time nb
  nlinarith only [hh]

theorem nb_le_mask (m j : ℕ) : nb m j≤ 4^(N m j) := by
  unfold nb
  rw [codes_length_eq_bank_card]
  have hh : (WeightedGlobalBank.bank (N m j) (T m j)).card≤ 3^(N m j) :=
    (Finset.card_le_univ _).trans_eq (by simp [TernaryJointType.TritWord])
  exact hh.trans (Nat.pow_le_pow_left (by decide) _)

def workAt (free m j : ℕ) : ℕ := free+4^(N m j)
def headerAt (free m j : ℕ) : ℕ := workAt free m j+2*N m j+1
def endAt (free m j : ℕ) : ℕ := headerAt free m j+8

/-- The physical locations are derived from the free pointer and a computed
mask span. No header address, bank length, or power-table pointer is advice. -/
def allocateBody (pPower pPrefix : ℕ) : Stmt :=
  .set 4 (v 0 *' v 1) ;;
  .set 5 (k 600000000000000000000 *' v 4) ;;
  .call pPower [k 4,v 5] 6 ;;
  .set 7 (v 3 +' v 6) ;;
  .set 8 (v 7 +' k 2 *' v 5 +' k 1) ;;
  .call pPrefix [v 0,v 1,v 2,v 8,v 3,v 7] 0

def allocateTime (m j : ℕ) : ℕ := LightNatPower.time (N m j)+time m j+200

theorem allocate_meets {pMain pPower pPrefix pSetup pPowers pEnum m j F free d : ℕ}
    (hmain : P[pMain]?=some (allocateBody pPower pPrefix))
    (hpower : P[pPower]?=some LightNatPower.body)
    (hprefix : P[pPrefix]?=some (body pPower pSetup))
    (hsetup : P[pSetup]?=some (LightWeightedEnumerationSetup.body pPowers pEnum))
    (hpowers : P[pPowers]?=some powTableBody)
    (henum : P[pEnum]?=some (LightCacheEnumeration.body pEnum))
    (μ : ℕ→ ℤ) (hw : (lim.space:ℤ)≤ lim.word)
    (hspace : endAt free m j≤ lim.space) (hword : (word m j F:ℤ)≤ lim.word)
    (hd : d+N m j+4≤ lim.depth) :
    Meets lim P pMain d [j,m,F,free] μ (allocateTime m j)
      (fun r ν=>r=(headerAt free m j:ℤ) ∧
        Seg ν (headerAt free m j) (header m j F free (workAt free m j)) ∧
        Seg ν free ((codes (N m j) (T m j)).map (fun (c:ℕ)=>(c:ℤ))) ∧
        Powers ν (workAt free m j) (2*N m j) ∧ Kept μ ν free) := by
  have hbudget (x : ℕ) (hx : x≤ word m j F) : (x:ℤ)≤ lim.word :=
    (Int.ofNat_le.mpr hx).trans hword
  have hprod : j*m≤ N m j := by unfold N; omega
  have hN:= hbudget (N m j) (by unfold word; generalize 4^(N m j+1)=q; omega)
  have h2N:= hbudget (2*N m j) (by unfold word; generalize 4^(N m j+1)=q; omega)
  have hjm:= hbudget (j*m) (by unfold word; generalize 4^(N m j+1)=q; omega)
  have hconstant:= hbudget 600000000000000000000 (by unfold word; generalize 4^(N m j+1)=q; omega)
  have hcontrol := hbudget (3413539902549447179746664*N m j+3413539902549447179746924) (by unfold word; generalize 4^(N m j+1)=q; omega)
  have hmask:= hbudget (4^(N m j+1)) (by unfold word; generalize 4^(N m j+1)=q; omega)
  have hspan : ((4^(N m j):ℕ):ℤ)≤ lim.word :=
    (Int.ofNat_le.mpr (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))).trans hmask
  have h4 : (4:ℤ)≤ lim.word := by
    have hh : 4≤ 4^(N m j+1) := by
      have hp : 1≤ 4^(N m j) := Nat.one_le_pow _ _ (by decide)
      simpa [pow_succ] using Nat.mul_le_mul_right 4 hp
    exact (Int.ofNat_le.mpr hh).trans hmask
  have hpow (i : ℕ) (hi : i≤ N m j) : ((4^i:ℕ):ℤ)≤ lim.word :=
    (Int.ofNat_le.mpr (Nat.pow_le_pow_right (by decide) hi)).trans hspan
  have hspaceZ : ((endAt free m j:ℕ):ℤ)≤(lim.space:ℤ) := by exact_mod_cast hspace
  dsimp [endAt,headerAt,workAt] at hspaceZ
  push_cast at hspaceZ
  norm_num only [Nat.cast_ofNat] at hspaceZ
  have hpNnonneg : (0:ℤ)≤(4:ℤ)^(N m j) := by positivity
  have hbase : (free:ℤ)≤lim.word :=by omega
  have hwork : (workAt free m j:ℤ)≤lim.word :=by
    dsimp [workAt]; push_cast; norm_num only [Nat.cast_ofNat]; omega
  have hheader : (headerAt free m j:ℤ)≤lim.word :=by
    dsimp [headerAt,workAt]; push_cast; norm_num only [Nat.cast_ofNat]; omega
  have hNN : (600000000000000000000:ℤ)*((j:ℤ)*(m:ℤ))≤ lim.word := by simpa [N] using hN
  have hworkAdd : (free:ℤ)+(4:ℤ)^(N m j)≤ lim.word := by simpa [workAt] using hwork
  have hheaderAdd : (workAt free m j:ℤ)+2*(N m j:ℤ)+1≤ lim.word := by
    simpa [headerAt] using hheader
  apply Meets.of_body hmain
  unfold allocateBody allocateTime
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (j*m:ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightNatPower.time,time] <;> first | omega | (ring_nf; omega)) | omega | (simp [LightNatPower.time,time] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, LightNatPower.time,time] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (N m j:ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, N,LightNatPower.time,time] <;> first | omega | (ring_nf; omega)) | omega | (simp [N,LightNatPower.time,time] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, N,LightNatPower.time,time] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (LightNatPower.meets (d:= d+1) hpower μ hN hpow _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (LightNatPower.meets (d:= d+1) hpower μ hN hpow) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightNatPower.time,time] <;> first | omega | (ring_nf; omega)) | omega | (simp [LightNatPower.time,time] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, LightNatPower.time,time] <;> omega)
    on_goal -1 => (rintro rr ξ ⟨hr,hξ⟩ <;> try with_unfolding_none refine Ends.skip ?_))
  subst ξ
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (workAt free m j:ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hr,workAt,Nat.cast_ofNat,LightNatPower.time,time] <;> first | omega | (ring_nf; omega)) | omega | (simp [hr,workAt,Nat.cast_ofNat,LightNatPower.time,time] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, hr,workAt,Nat.cast_ofNat,LightNatPower.time,time] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (headerAt free m j:ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, headerAt,LightNatPower.time,time] <;> first | omega | (ring_nf; omega)) | omega | (simp [headerAt,LightNatPower.time,time] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, headerAt,LightNatPower.time,time] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (meets (d:= d+1) (m:=m) (j:=j) (F:=F) (dst:=headerAt free m j) (bank:=free) (work:=workAt free m j) hprefix hpower hsetup hpowers henum μ hw (by unfold workAt; exact Nat.add_le_add_left (nb_le_mask m j) _) (by unfold headerAt; omega) hspace hword (by omega) _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (meets (d:= d+1) (m:=m) (j:=j) (F:=F) (dst:=headerAt free m j) (bank:=free) (work:=workAt free m j) hprefix hpower hsetup hpowers henum μ hw (by unfold workAt; exact Nat.add_le_add_left (nb_le_mask m j) _) (by unfold headerAt; omega) hspace hword (by omega)) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightNatPower.time,time] <;> first | omega | (ring_nf; omega)) | omega | (simp [LightNatPower.time,time] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, LightNatPower.time,time] <;> omega)
    on_goal -1 => (rintro result ν hresult <;> try with_unfolding_none refine Ends.skip ?_))
  exact hresult

def allocatedProgram : Program := program++[allocateBody 1 0]

theorem allocated_program_meets {m j F free d : ℕ} (μ : ℕ→ ℤ)
    (hw : (lim.space:ℤ)≤ lim.word) (hspace : endAt free m j≤ lim.space)
    (hword : (word m j F:ℤ)≤ lim.word) (hd : d+N m j+4≤ lim.depth) :
    Meets lim allocatedProgram 5 d [j,m,F,free] μ (allocateTime m j)
      (fun r ν=>r=(headerAt free m j:ℤ) ∧
        Seg ν (headerAt free m j) (header m j F free (workAt free m j)) ∧
        Seg ν free ((codes (N m j) (T m j)).map (fun (c:ℕ)=>(c:ℤ))) ∧
        Powers ν (workAt free m j) (2*N m j) ∧ Kept μ ν free) :=
  allocate_meets rfl rfl rfl rfl rfl rfl μ hw hspace hword hd

theorem allocateTime_bound (m j : ℕ) :
    allocateTime m j≤ 1000*(N m j+1)*(nb m j+1)+20*j+1000 := by
  have hh:= time_bound m j
  unfold allocateTime LightNatPower.time
  nlinarith only [hh,Nat.zero_le (N m j*nb m j)]

theorem allocateTime_le_bank_work {m : ℕ} (hm : 0<m) (j : ℕ) :
    allocateTime m j≤2000*(N m j+1)*(nb m j+1) :=by
  have hjm : j≤j*m :=Nat.le_mul_of_pos_right _ hm
  have hjN : j≤N m j :=by unfold N; omega
  have hh:=allocateTime_bound m j
  nlinarith only [hh,hjN,Nat.zero_le (N m j*nb m j),Nat.zero_le (nb m j)]

end ThreeSum.LightWeightedGlobalPrefixSetup
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


