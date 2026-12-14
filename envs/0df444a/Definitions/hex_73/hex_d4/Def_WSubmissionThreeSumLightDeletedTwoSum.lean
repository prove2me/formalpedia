-- Prove2me | Definitions.hex_73.hex_d4.Def_WSubmissionThreeSumLightDeletedTwoSum
-- name    : WSubmissionThreeSumLightDeletedTwoSum
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T12:30:52.157473+00:00
-- url     : https://prove2.me/theorems/73d4c06b-0222-59af-8e90-d2060e4847c6
-- title:
--   W module Submission.ThreeSum.LightDeletedTwoSum
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_35.hex_ed.Def_WSubmissionThreeSumLightColoredTwoSum
import Definitions.hex_21.hex_5c.Def_WSubmissionThreeSumLightOriginalBucketFilter
import Definitions.hex_ba.hex_ac.Def_WSubmissionThreeSumApspLangTactics
import Definitions.hex_6a.hex_7b.Def_WSubmissionThreeSumApspLangRegions
import Definitions.hex_53.hex_1b.Def_WSubmissionThreeSumLightSubsetAddress
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/-! Exact two-sum cleanup over a physically stored list of deleted ORIGINAL record indices. -/
noncomputable section
namespace ThreeSum.LightDeletedTwoSum
open Light ThreeSum.LightSubsetAddress
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000

def Hit (ids : ℕ → ℕ) (values scan target : ℕ → ℤ) (targetN scanN j : ℕ) (sign : ℤ) : Prop :=
  ∃ i<j, LightColoredTwoSum.Hit scan target targetN scanN (values (ids i)) sign

def flag (ids : ℕ → ℕ) (values scan target : ℕ → ℤ) (targetN scanN j : ℕ) (sign : ℤ) : ℕ :=
  if Hit ids values scan target targetN scanN j sign then 1 else 0

@[simp] theorem flag_zero (ids : ℕ → ℕ) (values scan target : ℕ → ℤ) (targetN scanN : ℕ) (sign : ℤ) :
    flag ids values scan target targetN scanN 0 sign=0 := by simp [flag,Hit]

theorem flag_le_one (ids : ℕ → ℕ) (values scan target : ℕ → ℤ) (targetN scanN j : ℕ) (sign : ℤ) :
    flag ids values scan target targetN scanN j sign≤1 := by unfold flag; split <;> omega

theorem hit_succ (ids : ℕ → ℕ) (values scan target : ℕ → ℤ) (targetN scanN j : ℕ) (sign : ℤ) :
    Hit ids values scan target targetN scanN (j+1) sign ↔
      Hit ids values scan target targetN scanN j sign ∨
        LightColoredTwoSum.Hit scan target targetN scanN (values (ids j)) sign := by
  unfold Hit
  constructor
  · rintro ⟨i,hi,hh⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · exact Or.inl ⟨i,hi,hh⟩
    · exact Or.inr hh
  · rintro (⟨i,hi,hh⟩ | hh)
    · exact ⟨i,by omega,hh⟩
    · exact ⟨j,by omega,hh⟩

def roundBody (pTwoSum : ℕ) : Stmt :=
  .set 13 (M (v 0 +' v 12)) ;;
  .set 14 (M (v 2 +' v 13)) ;;
  .call pTwoSum [v 4,v 5,v 6,v 7,v 8,v 9,v 14,v 10] 15 ;;
  .ite (k 0 <' v 15) (.set 11 (k 1)) .skip

def body (pTwoSum : ℕ) : Stmt := .set 11 (k 0) ;; .for 12 (v 1) (roundBody pTwoSum) ;; .set 0 (v 11)
def time (badN scanN L : ℕ) : ℕ := badN*(LightColoredTwoSum.time scanN L+200)+100

def Inv (μ : ℕ → ℤ) (badBase badN valuesBase originalN scanBase scanN targetBase targetN powers L : ℕ)
    (sign : ℤ) (ids : ℕ → ℕ) (values scan target : ℕ → ℤ) (j : ℕ) (σ : State) : Prop :=
  ∃ index bad result : ℤ,
    σ=⟨frame [badBase,badN,valuesBase,originalN,scanBase,scanN,targetBase,targetN,powers,L,sign,
      flag ids values scan target targetN scanN j sign,j,index,bad,result],μ⟩

variable {lim : Limits} {P : Program}

theorem meets {pMain pTwoSum pLookup pSearch badBase badN valuesBase originalN scanBase scanN targetBase targetN
    powers W L U d : ℕ} (sign : ℤ)
    (hmain : P[pMain]?=some (body pTwoSum))
    (htwo : P[pTwoSum]?=some (LightColoredTwoSum.body pLookup))
    (hlookup : P[pLookup]?=some (LightBandLookup.body pSearch))
    (hsearch : P[pSearch]?=some (LightBandLookup.searchBody pSearch))
    (μ : ℕ → ℤ) (ids : ℕ → ℕ) (values scan target : ℕ → ℤ)
    (hw : (lim.space : ℤ)≤lim.word)
    (hbadSpace : badBase+badN≤lim.space) (hvaluesSpace : valuesBase+originalN≤lim.space)
    (hscanSpace : scanBase+scanN≤lim.space) (htargetSpace : targetBase+targetN≤lim.space)
    (hspace : powers+(W+1)≤lim.space)
    (hword : ((targetN+2^(W+1)+16 : ℕ) : ℤ)≤lim.word)
    (hids : ∀ i<badN, ids i<originalN) (hreadIds : ∀ i<badN, μ (badBase+i)=(ids i : ℤ))
    (hvalues : ∀ i<originalN, |values i|≤U) (hreadValues : ∀ i<originalN, μ (valuesBase+i)=values i)
    (hscan : ∀ i<scanN, |scan i|≤U) (hreadScan : ∀ i<scanN, μ (scanBase+i)=scan i)
    (hreadTarget : ∀ i<targetN, μ (targetBase+i)=target i)
    (hsign : |sign|≤1) (hvalueWord : 2*(U : ℤ)+3≤lim.word)
    (hpowers : Powers μ powers W)
    (hsorted : ∀ i j, i<j → j<targetN → target i<target j)
    (hL : L≤W) (htargetN : targetN<2^L) (hd : d+L+3≤lim.depth) :
    Meets lim P pMain d [badBase,badN,valuesBase,originalN,scanBase,scanN,targetBase,targetN,powers,L,sign] μ
      (time badN scanN L)
      (fun r ν => r=(flag ids values scan target targetN scanN badN sign : ℤ) ∧ ν=μ) := by
  apply Meets.of_body hmain
  unfold body time
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (0) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightColoredTwoSum.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [LightColoredTwoSum.time] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, LightColoredTwoSum.time] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  refine Ends.pieceThen (Ends.for (T := badN*(LightColoredTwoSum.time scanN L+200)+20)
    (Q := Inv μ badBase badN valuesBase originalN scanBase scanN targetBase targetN powers L sign ids values scan target badN)
    (Inv μ badBase badN valuesBase originalN scanBase scanN targetBase targetN powers L sign ids values scan target)
    badN (LightColoredTwoSum.time scanN L+150)
    ?start ?round ?done ?bound (hT := by (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega))))) ?after (hT := by (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega))))
  case start =>
    refine ⟨0,0,0,?_⟩
    simp [update_frame_setLocal]
    change frame [(badBase : ℤ),badN,valuesBase,originalN,scanBase,scanN,targetBase,targetN,powers,L,sign,0,0]=
      frame ([(badBase : ℤ),badN,valuesBase,originalN,scanBase,scanN,targetBase,targetN,powers,L,sign,0,0]++[0,0,0])
    exact (frame_append_zeros _ 3).symm
  case round =>
    rintro j _ hj _ ⟨index,bad,result,rfl⟩
    have hid := hids j hj
    have hIdRead := hreadIds j hj
    have hValueRead := hreadValues _ hid
    have hValueBounds := abs_le.mp (hvalues _ hid)
    have hf := flag_le_one ids values scan target targetN scanN j sign
    have hc := LightColoredTwoSum.meets (d := d+1) (values (ids j)) sign htwo hlookup hsearch μ scan target
      hw hscanSpace htargetSpace hspace hword hscan (hvalues _ hid) hsign hvalueWord
      hreadScan hreadTarget hpowers hsorted hL htargetN (by omega)
    unfold roundBody
    (focus
      (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
      refine Ends.setToThen (ids j : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hIdRead,LightColoredTwoSum.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [hIdRead,LightColoredTwoSum.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => (focus
                      try have := Std.space_le (by assumption)
                      try have := Std.const_le (by assumption)
                      simp [Limits.Addr, abs_le, -abs_mul, hIdRead,LightColoredTwoSum.time] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    (focus
      (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
      refine Ends.setToThen (values (ids j)) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hValueRead,LightColoredTwoSum.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [hValueRead,LightColoredTwoSum.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => (focus
                      try have := Std.space_le (by assumption)
                      try have := Std.const_le (by assumption)
                      simp [Limits.Addr, abs_le, -abs_mul, hValueRead,LightColoredTwoSum.time] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    (focus
      (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
      first | refine Ends.callToThen (hc _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (hc) ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightColoredTwoSum.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [LightColoredTwoSum.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => (focus
                      try have := Std.space_le (by assumption)
                      try have := Std.const_le (by assumption)
                      simp [Limits.Addr, abs_le, -abs_mul, LightColoredTwoSum.time] <;> omega)
      on_goal -1 => (rintro out ν ⟨hout,hmem⟩ <;> try with_unfolding_none refine Ends.skip ?_))
    subst ν
    have hfound := LightColoredTwoSum.flag_le_one scan target targetN scanN (values (ids j)) sign
    (focus
      (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
      refine Ends.iteIffThen ((0 : ℤ)<(LightColoredTwoSum.flag scan target targetN scanN (values (ids j)) sign : ℤ)) (fun hp => ?_) (fun hn => ?_) ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hout,LightColoredTwoSum.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [hout,LightColoredTwoSum.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => (focus
                      try have := Std.space_le (by assumption)
                      try have := Std.const_le (by assumption)
                      simp [Limits.Addr, abs_le, -abs_mul, hout,LightColoredTwoSum.time] <;> omega)
      all_goals (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_))
    · have hcurrent : LightColoredTwoSum.Hit scan target targetN scanN (values (ids j)) sign := by
        by_contra hh
        simp [LightColoredTwoSum.flag,hh] at hp
      have hnext : flag ids values scan target targetN scanN (j+1) sign=1 := by
        unfold flag
        rw [if_pos ((hit_succ ids values scan target targetN scanN j sign).mpr (Or.inr hcurrent))]
      (focus
        (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
        refine Ends.setToThen (1) ?_ ?_ ?_
        on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightColoredTwoSum.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [LightColoredTwoSum.time] <;> first | omega | (ring_nf; omega)))
        on_goal -1 => (focus
                        try have := Std.space_le (by assumption)
                        try have := Std.const_le (by assumption)
                        simp [Limits.Addr, abs_le, -abs_mul, LightColoredTwoSum.time] <;> omega)
        try with_unfolding_none refine Ends.skip ?_)
      refine ⟨by simp,(ids j : ℤ),values (ids j),out,?_⟩
      simp [update_frame_setLocal,hnext]
    · have hcurrent : ¬LightColoredTwoSum.Hit scan target targetN scanN (values (ids j)) sign := by
        intro hh
        simp [LightColoredTwoSum.flag,hh] at hn
      have hnext : flag ids values scan target targetN scanN (j+1) sign=flag ids values scan target targetN scanN j sign := by
        simp only [flag,hit_succ,or_false,hcurrent]
      refine Ends.skip ⟨by simp,(ids j : ℤ),values (ids j),out,?_⟩
      simp [update_frame_setLocal,hnext]
  case done => intro σ _ hshape; exact hshape
  case bound =>
    rintro j _ hj _ ⟨index,bad,result,rfl⟩
    (focus
      try have := Std.space_le (by assumption)
      try have := Std.const_le (by assumption)
      simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
  case after =>
    rintro _ ⟨index,bad,result,rfl⟩
    have hf := flag_le_one ids values scan target targetN scanN badN sign
    (focus
      (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
      refine Ends.setToThen (flag ids values scan target targetN scanN badN sign : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => (focus
                      try have := Std.space_le (by assumption)
                      try have := Std.const_le (by assumption)
                      simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    exact ⟨by simp,rfl⟩

def program : Program := [body 1,LightColoredTwoSum.body 2,LightBandLookup.body 3,LightBandLookup.searchBody 3]

end ThreeSum.LightDeletedTwoSum
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


