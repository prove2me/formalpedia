-- Prove2me | Definitions.hex_1e.hex_c6.Def_WSubmissionThreeSumLightPairSearchMain
-- name    : WSubmissionThreeSumLightPairSearchMain
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T12:19:49.944089+00:00
-- url     : https://prove2.me/theorems/1ec6a14e-3ca7-5107-8bdc-ef56b90e372c
-- title:
--   W module Submission.ThreeSum.LightPairSearchMain
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_48.hex_8a.Def_WSubmissionThreeSumLightPairSearch
import Definitions.hex_ba.hex_ac.Def_WSubmissionThreeSumApspLangTactics
import Definitions.hex_6a.hex_7b.Def_WSubmissionThreeSumApspLangRegions
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

namespace ThreeSum.LightPairSearch
open Light
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000

def body (pRow : ℕ) : Stmt :=
  .set 2 (k 0) ;;
  .for 3 (v 0) (.call pRow [v 0,v 3,v 1,v 2] 2) ;;
  .set 0 (v 2)

def time (q T : ℕ) : ℕ := q*(rowTime q T+60)+20

def Inv (I : (ℕ → ℤ) → Prop) (q ctx : ℕ)
    (good : ℕ → ℕ → Prop) [DecidableRel good] (i : ℕ) (σ : State) : Prop :=
  ∃ ν : ℕ → ℤ, σ=⟨frame [q,ctx,first (goodCode q good) (i*q),i],ν⟩ ∧ I ν

variable {lim : Limits} {P : Program}

theorem meets {pMain pRow pPred q ctx T d : ℕ}
    (hmain : P[pMain]?=some (body pRow)) (hrow : P[pRow]?=some (rowBody pPred))
    (good : ℕ → ℕ → Prop) [DecidableRel good] (I : (ℕ → ℤ) → Prop)
    (hq : 0<q) (μ : ℕ → ℤ) (hI : I μ)
    (hword : ((q*q+q+ctx+20 : ℕ) : ℤ) ≤ lim.word)
    (hd : d+1<lim.depth)
    (hpred : ∀ u<q, ∀ v<q, ∀ ν, I ν → Meets lim P pPred (d+2) [u,v,ctx] ν T
      (fun r ξ => r=(if good u v then 1 else 0) ∧ I ξ)) :
    Meets lim P pMain d [q,ctx] μ (time q T)
      (fun r ν => r=(first (goodCode q good) (q*q) : ℤ) ∧ I ν) := by
  have hqW : (q : ℤ)≤lim.word := by omega
  have hctxW : (ctx : ℤ)≤lim.word := by omega
  apply Meets.of_body hmain
  unfold body time
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (0 : ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, rowTime] <;> first | omega | (ring_nf; omega)) | omega | (simp [rowTime] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, rowTime] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  refine Ends.pieceThen (Ends.for (T := q*(rowTime q T+60)+10)
    (Q := Inv I q ctx good q) (Inv I q ctx good) q (rowTime q T+40)
    ?_ ?_ ?_ ?_ (hT := by (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega))))) ?_ (hT := by (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega))))
  · exact ⟨μ,by simp [Inv,first,update_frame_setLocal],hI⟩
  · rintro i _ hi _ ⟨ν,rfl,hν⟩
    have hcode : i*q≤q*q := Nat.mul_le_mul_right q (by omega)
    have hpref := first_le (goodCode q good) (i*q)
    have hiW : (i : ℤ)≤lim.word := by omega
    have hcall := row_meets (d := d+1) hrow good I hq hi ν hν hword (by omega)
      (fun v hv ξ hξ => hpred i hi v hv ξ hξ)
    (focus
      (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
      first | refine Ends.callToThen (hcall _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (hcall) ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => (focus
                      try have := Std.space_le (by assumption)
                      try have := Std.const_le (by assumption)
                      simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      on_goal -1 => (rintro result ξ ⟨hr,hξ⟩ <;> try with_unfolding_none refine Ends.skip ?_))
    refine ⟨by simp,ξ,?_,hξ⟩
    simp [setLocal,hr,update_frame_setLocal]
  · intro σ _ hshape; exact hshape
  · rintro i _ hi _ ⟨ν,rfl,hν⟩; simp
  · rintro σ ⟨ν,rfl,hν⟩
    have hpref := first_le (goodCode q good) (q*q)
    (focus
      (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
      refine Ends.setToThen (first (goodCode q good) (q*q) : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => (focus
                      try have := Std.space_le (by assumption)
                      try have := Std.const_le (by assumption)
                      simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    exact ⟨rfl,hν⟩

theorem time_bound (q T : ℕ) (hq : 0<q) : time q T≤q*q*(T+200)+100 := by
  have hsq : q≤q*q := by nlinarith
  unfold time rowTime
  nlinarith

/-- Correctness of the finite exhaustive search, including its no-hit case. -/
theorem first_pair_spec (q : ℕ) (hq : 0<q) (good : ℕ → ℕ → Prop) [DecidableRel good] :
    (first (goodCode q good) (q*q)=0 ↔ ∀ u<q, ∀ v<q, ¬good u v) ∧
    (∀ code, first (goodCode q good) (q*q)=code+1 →
      code/q<q ∧ code%q<q ∧ good (code/q) (code%q) ∧
      ∀ u<q, ∀ v<q, u*q+v<code → ¬good u v) := by
  have hs := first_spec (goodCode q good) (q*q)
  constructor
  · rw [hs.1]
    constructor
    · intro h u hu v hv
      have ht : u*q+v<q*q := by
        have hh := Nat.mul_le_mul_right q (show u+1≤q by omega)
        nlinarith
      exact fun hg => h _ ht ((goodCode_pair q u v hq hv good).mpr hg)
    · intro h code hc
      exact h _ ((Nat.div_lt_iff_lt_mul hq).mpr hc) _ (Nat.mod_lt _ hq)
  · intro code hc
    obtain ⟨hcode,hgood,hmin⟩ := hs.2 code hc
    refine ⟨(Nat.div_lt_iff_lt_mul hq).mpr hcode,Nat.mod_lt _ hq,hgood,?_⟩
    intro u hu v hv hlt hg
    exact hmin _ hlt ((goodCode_pair q u v hq hv good).mpr hg)

end ThreeSum.LightPairSearch
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


