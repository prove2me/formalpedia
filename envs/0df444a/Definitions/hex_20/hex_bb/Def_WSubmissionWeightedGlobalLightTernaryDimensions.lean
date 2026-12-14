-- Prove2me | Definitions.hex_20.hex_bb.Def_WSubmissionWeightedGlobalLightTernaryDimensions
-- name    : WSubmissionWeightedGlobalLightTernaryDimensions
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T13:30:20.300189+00:00
-- url     : https://prove2.me/theorems/20bba835-48b4-5a10-9019-f293f1afcfa5
-- title:
--   W module Submission.Weighted.Global.LightTernaryDimensions
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_1e.hex_ae.Def_WSubmissionWeightedGlobalBank
import Definitions.hex_fe.hex_42.Def_WSubmissionThreeSumLightArray
import Definitions.hex_2b.hex_83.Def_WSubmissionWeightedGlobalLightTernaryDigitLength
import Definitions.hex_df.hex_5a.Def_WSubmissionThreeSumLightNatPower
import Definitions.hex_24.hex_34.Def_WSubmissionThreeSumTernaryExtensionCandidates
import Definitions.hex_ba.hex_ac.Def_WSubmissionThreeSumApspLangTactics
import Definitions.hex_6a.hex_7b.Def_WSubmissionThreeSumApspLangRegions
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
/-
Adapted from proof-factory/3sum-bound, commit
8af82141280754b0c46d3dacb926426265da6f99. Apache-2.0.
Global caller migration for weighted caches and the new rational type.
This source is a proof obligation until it has passed Lean checking.
-/

namespace ThreeSum.LightWeightedGlobalDimensions
open Light WeightedGlobalSignedPadding TernaryExtensionEncoding
set_option maxHeartbeats 3000000

def body (M b p K : ℕ) : Stmt :=
  .set 3 (v 0 *' v 0) ;;
  .call 1 [v 3,k M] 4 ;;
  .call 2 [v 1,k b,v 4] 5 ;;
  .set 8 (k (8*p^(4*K)) *' (v 5 +' k 3)) ;;
  .call 1 [v 8,k p] 6 ;;
  .call 3 [k p,v 6] 7 ;;
  .store (v 2) (v 4) ;;
  .store (v 2 +' k 1) (v 5) ;;
  .store (v 2 +' k 2) (v 6) ;;
  .store (v 2 +' k 3) (v 7) ;;
  .set 0 (v 7)

def program (M b p K : ℕ) : Program :=
  [body M b p K,LightWeightedGlobalDigitLength.clogBody,
    LightWeightedGlobalDigitLength.body 1,LightNatPower.body]

def r (M n : ℕ) := Nat.clog M (n^2)
def J (M b n U : ℕ) := paddedLength b U (r M n)
def dim (M b p K n U : ℕ) := menuDegree p (J M b n U+2) K

def word (M b p K n U : ℕ) : ℕ :=
  2*(LightWeightedGlobalDigitLength.word M (n^2)+LightWeightedGlobalDigitLength.word b (4*U+1)+
    LightWeightedGlobalDigitLength.word p (8*(J M b n U+3)*p^(4*K))+
    p^(dim M b p K n U)+r M n+J M b n U+dim M b p K n U+100)

def time (M b p K n U : ℕ) : ℕ :=
  LightWeightedGlobalDigitLength.clogTime M (n^2)+LightWeightedGlobalDigitLength.time b U+
    LightWeightedGlobalDigitLength.clogTime p (8*(J M b n U+3)*p^(4*K))+
    LightNatPower.time (dim M b p K n U)+250

variable {lim : Limits} {depth : ℕ}

theorem program_meets {M b p K n U dst : ℕ} [Fact p.Prime]
    (μ : ℕ → ℤ) (hM : 1<M) (hb : 1<b) (hn : 0<n)
    (hw : (lim.space : ℤ)≤lim.word) (hspace : dst+4≤lim.space)
    (hdepth : depth+1<lim.depth) (hword : (word M b p K n U : ℤ)≤lim.word) :
    Meets lim (program M b p K) 0 depth [n,U,dst] μ (time M b p K n U)
      (fun z ν => z=((p^(dim M b p K n U) : ℕ) : ℤ) ∧
        Seg ν dst [(r M n : ℤ),J M b n U,dim M b p K n U,(p^(dim M b p K n U) : ℕ)] ∧
        Kept μ ν dst) := by
  have hbudget (v : ℕ) (hv : v≤word M b p K n U) : (v : ℤ)≤lim.word :=
    (Int.ofNat_le.mpr hv).trans hword
  have hMword := hbudget (LightWeightedGlobalDigitLength.word M (n^2)) (by unfold word; omega)
  have hBword : ((LightWeightedGlobalDigitLength.word b (4*U+1)+r M n+4 : ℕ) : ℤ)≤lim.word := by
    apply hbudget
    unfold word
    omega
  have hPword := hbudget (LightWeightedGlobalDigitLength.word p (8*(J M b n U+3)*p^(4*K))) (by unfold word; omega)
  have hMliteral : (M : ℤ)≤lim.word := by unfold LightWeightedGlobalDigitLength.word at hMword; omega
  have hBliteral : (b : ℤ)≤lim.word := by unfold LightWeightedGlobalDigitLength.word at hBword; omega
  have hPliteral : (p : ℤ)≤lim.word := by unfold LightWeightedGlobalDigitLength.word at hPword; omega
  have hRword := hbudget (r M n) (by unfold word; omega)
  have hJword := hbudget (J M b n U) (by unfold word; omega)
  have hDword := hbudget (dim M b p K n U) (by unfold word; omega)
  have hQword := hbudget (p^(dim M b p K n U)) (by unfold word; omega)
  have hn2Word := hbudget (n^2) (by unfold word LightWeightedGlobalDigitLength.word; omega)
  have hnWord : (n : ℤ)≤lim.word := by
    have hh : n≤n^2 := by nlinarith
    exact (Int.ofNat_le.mpr hh).trans hn2Word
  have hn2Nonneg : 0≤(n : ℤ)*(n : ℤ) := by positivity
  have hn2Int : (n : ℤ)*(n : ℤ)≤lim.word := by simpa only [pow_two,Nat.cast_mul] using hn2Word
  have htarget : 0<8*(J M b n U+3)*p^(4*K) := by have hp := (Fact.out : p.Prime).pos; positivity
  have htargetWord := hbudget (8*(J M b n U+3)*p^(4*K)) (by unfold word LightWeightedGlobalDigitLength.word; omega)
  have hconstantWord : ((8*p^(4*K) : ℕ) : ℤ)≤lim.word := by
    have hh : 8*p^(4*K)≤8*(J M b n U+3)*p^(4*K) :=
      Nat.mul_le_mul_right _ (by omega : 8≤8*(J M b n U+3))
    exact (Int.ofNat_le.mpr hh).trans htargetWord
  have hJ3Word := hbudget (J M b n U+3) (by unfold word; omega)
  have hpow (i : ℕ) (hi : i≤dim M b p K n U) : ((p^i : ℕ) : ℤ)≤lim.word :=
    (Int.ofNat_le.mpr (Nat.pow_le_pow_right (by have := (Fact.out : p.Prime).one_lt; omega) hi)).trans hQword
  apply Meets.of_body (by rfl)
  unfold body time
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (n^2 : ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, pow_two,LightWeightedGlobalDigitLength.clogTime,LightWeightedGlobalDigitLength.time,LightNatPower.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [pow_two,LightWeightedGlobalDigitLength.clogTime,LightWeightedGlobalDigitLength.time,LightNatPower.time] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, pow_two,LightWeightedGlobalDigitLength.clogTime,LightWeightedGlobalDigitLength.time,LightNatPower.time] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (LightWeightedGlobalDigitLength.clog_meets (P := program M b p K) (p := 1) (d := depth+1) rfl μ hM (by positivity : 0<n^2) hMword _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (LightWeightedGlobalDigitLength.clog_meets (P := program M b p K) (p := 1) (d := depth+1) rfl μ hM (by positivity : 0<n^2) hMword) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightWeightedGlobalDigitLength.clogTime,LightWeightedGlobalDigitLength.time,LightNatPower.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [LightWeightedGlobalDigitLength.clogTime,LightWeightedGlobalDigitLength.time,LightNatPower.time] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, LightWeightedGlobalDigitLength.clogTime,LightWeightedGlobalDigitLength.time,LightNatPower.time] <;> omega)
    on_goal -1 => (rintro rr ν ⟨hr,hν⟩ <;> try with_unfolding_none refine Ends.skip ?_))
  subst ν
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (LightWeightedGlobalDigitLength.meets (P := program M b p K) (pMain := 2) (pClog := 1) (d := depth+1) rfl rfl μ hb (by omega) hBword _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (LightWeightedGlobalDigitLength.meets (P := program M b p K) (pMain := 2) (pClog := 1) (d := depth+1) rfl rfl μ hb (by omega) hBword) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, r,hr,LightWeightedGlobalDigitLength.clogTime,LightWeightedGlobalDigitLength.time,LightNatPower.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [r,hr,LightWeightedGlobalDigitLength.clogTime,LightWeightedGlobalDigitLength.time,LightNatPower.time] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, r,hr,LightWeightedGlobalDigitLength.clogTime,LightWeightedGlobalDigitLength.time,LightNatPower.time] <;> omega)
    on_goal -1 => (rintro jj ν ⟨hj,hν⟩ <;> try with_unfolding_none refine Ends.skip ?_))
  subst ν
  have htInt : ((8*p^(4*K) : ℕ) : ℤ)*((J M b n U : ℤ)+3)≤lim.word := by
    convert htargetWord using 1 <;> push_cast <;> ring
  push_cast at hconstantWord htInt
  have hconstantNonneg : 0≤(8 : ℤ)*(p : ℤ)^(4*K) := by positivity
  have htNonneg : 0≤(8 : ℤ)*(p : ℤ)^(4*K)*((J M b n U : ℤ)+3) := by positivity
  dsimp only [J,r] at htInt htNonneg hJ3Word
  have htAlias : (8 : ℤ)*(p : ℤ)^(4*K)*((paddedLength b U (Nat.clog M (n^2)) : ℤ)+3)=
      8*((paddedLength b U (Nat.clog M (n^2)) : ℤ)+3)*(p : ℤ)^(4*K) := by ring
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (8*(J M b n U+3)*p^(4*K) : ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, J,hj,r,hr,LightWeightedGlobalDigitLength.clogTime,LightWeightedGlobalDigitLength.time,LightNatPower.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [J,hj,r,hr,LightWeightedGlobalDigitLength.clogTime,LightWeightedGlobalDigitLength.time,LightNatPower.time] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, J,hj,r,hr,LightWeightedGlobalDigitLength.clogTime,LightWeightedGlobalDigitLength.time,LightNatPower.time] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (LightWeightedGlobalDigitLength.clog_meets (P := program M b p K) (p := 1) (d := depth+1) rfl μ (Fact.out : p.Prime).one_lt htarget hPword _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (LightWeightedGlobalDigitLength.clog_meets (P := program M b p K) (p := 1) (d := depth+1) rfl μ (Fact.out : p.Prime).one_lt htarget hPword) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightWeightedGlobalDigitLength.clogTime,LightWeightedGlobalDigitLength.time,LightNatPower.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [LightWeightedGlobalDigitLength.clogTime,LightWeightedGlobalDigitLength.time,LightNatPower.time] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, LightWeightedGlobalDigitLength.clogTime,LightWeightedGlobalDigitLength.time,LightNatPower.time] <;> omega)
    on_goal -1 => (rintro dd ν ⟨hd,hν⟩ <;> try with_unfolding_none refine Ends.skip ?_))
  subst ν
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (LightNatPower.meets (P := program M b p K) (p := 3) (d := depth+1) rfl μ hDword hpow _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (LightNatPower.meets (P := program M b p K) (p := 3) (d := depth+1) rfl μ hDword hpow) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, dim,menuDegree,hd,LightWeightedGlobalDigitLength.clogTime, LightWeightedGlobalDigitLength.time,LightNatPower.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [dim,menuDegree,hd,LightWeightedGlobalDigitLength.clogTime, LightWeightedGlobalDigitLength.time,LightNatPower.time] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, dim,menuDegree,hd,LightWeightedGlobalDigitLength.clogTime, LightWeightedGlobalDigitLength.time,LightNatPower.time] <;> omega)
    on_goal -1 => (rintro qq ν ⟨hq,hν⟩ <;> try with_unfolding_none refine Ends.skip ?_))
  subst ν
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.storeToThen (dst) (r M n) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, r,hr,LightNatPower.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [r,hr,LightNatPower.time] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, r,hr,LightNatPower.time] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.storeToThen (dst+1) (J M b n U) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, J,hj,r,LightNatPower.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [J,hj,r,LightNatPower.time] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, J,hj,r,LightNatPower.time] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.storeToThen (dst+2) (dim M b p K n U) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, dim,menuDegree,hd,LightNatPower.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [dim,menuDegree,hd,LightNatPower.time] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, dim,menuDegree,hd,LightNatPower.time] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.storeToThen (dst+3) (p^(dim M b p K n U)) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hq,LightNatPower.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [hq,LightNatPower.time] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, hq,LightNatPower.time] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (p^(dim M b p K n U) : ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hq,LightNatPower.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [hq,LightNatPower.time] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, hq,LightNatPower.time] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  refine ⟨rfl,?_,?_⟩
  · intro i hi
    have hi4 : i<4 := by simpa using hi
    interval_cases i <;> simp
  · ((try refine SameOn.cell ?_) <;> (intro x hx) <;> first | (((repeat ((with_reducible rename SameOn _ _ _ => h) <;> (try have := h x (by omega)) <;> revert h)) <;> intros <;> try simp only [Function.update_apply, wrote] at *) <;> omega) | (simp [] at hx <;> ((repeat ((with_reducible rename SameOn _ _ _ => h) <;> (try have := h x (by omega)) <;> revert h)) <;> intros <;> try simp only [Function.update_apply, wrote] at *) <;> omega) | (((repeat ((with_reducible rename SameOn _ _ _ => h) <;> (try have := h x (by omega)) <;> revert h)) <;> intros <;> try simp only [Function.update_apply, wrote] at *) <;> fail "The cell x may have changed. Each equation ν' x = ν x above comes from a promise SameOn K ν ν' whose condition holds at x. Look for the promise without an equation: its condition K x does not follow from the hypotheses."))

end ThreeSum.LightWeightedGlobalDimensions
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


