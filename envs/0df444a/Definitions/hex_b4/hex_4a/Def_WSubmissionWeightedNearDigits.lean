-- Prove2me | Definitions.hex_b4.hex_4a.Def_WSubmissionWeightedNearDigits
-- name    : WSubmissionWeightedNearDigits
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T08:38:36.885594+00:00
-- url     : https://prove2.me/theorems/b44a9fe9-b56f-5e88-b544-4f105047a68c
-- title:
--   W module Submission.Weighted.NearDigits
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_da.hex_1a.Def_WSubmissionWeightedEnumeration
import Definitions.hex_74.hex_72.Def_WSubmissionThreeSumLightTernaryRank
import Definitions.hex_6a.hex_7b.Def_WSubmissionThreeSumApspLangRegions
import Definitions.hex_53.hex_1b.Def_WSubmissionThreeSumLightSubsetAddress
import Definitions.hex_e0.hex_b9.Def_WSubmissionThreeSumTernaryCodeSemantics
import Definitions.hex_48.hex_86.Def_WSubmissionThreeSumTernaryJointType
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
/-
Adapted from c0ldzy17/Joshua Wharton, proof-factory/3sum-bound,
commit 8af82141280754b0c46d3dacb926426265da6f99. Apache-2.0.
Local change: cache digit costs (0,1705524319087108937388754,3413539902549447179746664); ordinary algebraic rank unchanged.
-/

/-! Actual canonical query digits and all-active Euler flags. -/
namespace ThreeSum.LightWeightedNearDigits
open Light ThreeSum.LightSubsetAddress
open ThreeSum.WeightedEnumeration (digitCost)
open ThreeSum.TernaryJointType ThreeSum.TernaryCodeSemantics

set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

def roundBody (pDigit : ℕ) : Stmt :=
  .set 6 (k 2 *' (v 0 -' k 1 -' v 5)) ;;
  .set 7 (v 6 +' k 1) ;;
  .call pDigit [k 2 *' v 0,v 6,v 7,v 1,v 2] 8 ;;
  .ite (v 8 =' k 2) (.store (v 3 +' v 5) (k 3413539902549447179746664))
    (.store (v 3 +' v 5) (k 1705524319087108937388754 *' v 8)) ;;
  .store (v 4 +' v 5) (k 1)

def body (pDigit : ℕ) : Stmt := .for 5 (v 0) (roundBody pDigit)
def time (N : ℕ) : ℕ := N*(LightTernaryCodes.digitTime (2*N)+240)+20

def Inv (μ : ℕ → ℤ) (N m powers caps active j : ℕ) (σ : State) : Prop :=
  ∃ lo hi dig : ℤ, ∃ ν : ℕ → ℤ,
    σ=⟨frame [N,m,powers,caps,active,j,lo,hi,dig],ν⟩ ∧
    SameOutside μ ν caps (active+N-caps) ∧
    (∀ i<j, ν (caps+i)=(digitCost (LightTernaryRank.digitAt N m i) : ℤ)) ∧
    (∀ i<j, ν (active+i)=1)

variable {lim : Limits} {P : Program}

theorem meets {pMain pDigit pErase N m powers caps active d : ℕ}
    (hmain : P[pMain]?=some (body pDigit))
    (hdigit : P[pDigit]?=some (LightTernaryCodes.digitBody pErase))
    (herase : P[pErase]?=some (LightMaskErase.body pErase))
    (μ : ℕ → ℤ) (hw : (lim.space : ℤ)≤lim.word)
    (hspace : powers+(2*N+1)≤lim.space)
    (hword : ((2^(2*N+1) : ℕ) : ℤ)≤lim.word)
    (hscalar : (3413539902549447179746924 : ℤ)≤lim.word)
    (hm : m<2^(2*N)) (hcaps : caps+N≤active) (hactive : active+N≤powers)
    (hpowers : Powers μ powers (2*N)) (hd : d+2*N+2≤lim.depth) :
    Meets lim P pMain d [N,m,powers,caps,active] μ (time N)
      (fun _ ν => (∀ i<N, ν (caps+i)=(digitCost (LightTernaryRank.digitAt N m i) : ℤ)) ∧
        (∀ i<N, ν (active+i)=1) ∧ SameOutside μ ν caps (active+N-caps)) := by
  have hcapLe : caps≤active+N := by omega
  have hspan : caps+(active+N-caps)=active+N := Nat.add_sub_of_le hcapLe
  have htwoword : (2 : ℤ)≤lim.word := by omega
  apply Meets.of_body hmain
  unfold body time
  refine Ends.for (Inv μ N m powers caps active) N (LightTernaryCodes.digitTime (2*N)+220)
    ?start ?round ?done ?bound (hT := by (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega))))
  case start =>
    refine ⟨0,0,0,μ,?_,SameOn.refl,?_,?_⟩
    · simp [update_frame_setLocal]
      change frame [(N : ℤ),m,powers,caps,active,0]=
        frame ([(N : ℤ),m,powers,caps,active,0]++[0,0,0])
      exact (frame_append_zeros _ 3).symm
    all_goals intro i hi; omega
  case round =>
    rintro j _ hj _ ⟨lo,hi,dig,ν,rfl,H,hcapsRead,hactiveRead⟩
    have hPowers : Powers ν powers (2*N) := by
      intro i hi
      rw [H _ (Or.inr (by omega))]
      exact hpowers i hi
    have hl : 2*(N-1-j)≤2*N := by omega
    have hh : 2*(N-1-j)+1≤2*N := by omega
    have hlo : 2*((N : ℤ)-1-(j : ℤ))=((2*(N-1-j) : ℕ) : ℤ) := by omega
    have hdigitBound := LightTernaryCodes.digit_le_two (2*N) (2*(N-1-j)) (2*(N-1-j)+1) m
    have hdigitEq : LightTernaryCodes.digit (2*N) (2*(N-1-j)) (2*(N-1-j)+1) m=
      LightTernaryRank.digitAt N m j := rfl
    have hc := LightTernaryCodes.digit_meets (d := d+1) hdigit herase ν hw hspace hword hPowers hl hh hm (by omega) htwoword
    unfold roundBody
    (focus
      (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
      refine Ends.setToThen (2*(N-1-j) : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hlo,LightTernaryCodes.digitTime] <;> first | omega | (ring_nf; omega)) | omega | (simp [hlo,LightTernaryCodes.digitTime] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => (focus
                      try have := Std.space_le (by assumption)
                      try have := Std.const_le (by assumption)
                      simp [Limits.Addr, abs_le, -abs_mul, hlo,LightTernaryCodes.digitTime] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    (focus
      (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
      refine Ends.setToThen (2*(N-1-j)+1 : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightTernaryCodes.digitTime] <;> first | omega | (ring_nf; omega)) | omega | (simp [LightTernaryCodes.digitTime] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => (focus
                      try have := Std.space_le (by assumption)
                      try have := Std.const_le (by assumption)
                      simp [Limits.Addr, abs_le, -abs_mul, LightTernaryCodes.digitTime] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    (focus
      (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
      first | refine Ends.callToThen (hc _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (hc) ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightTernaryCodes.digitTime] <;> first | omega | (ring_nf; omega)) | omega | (simp [LightTernaryCodes.digitTime] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => (focus
                      try have := Std.space_le (by assumption)
                      try have := Std.const_le (by assumption)
                      simp [Limits.Addr, abs_le, -abs_mul, LightTernaryCodes.digitTime] <;> omega)
      on_goal -1 => (rintro r ξ ⟨hr,hmem⟩ <;> try with_unfolding_none refine Ends.skip ?_))
    subst ξ
    (focus
      (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
      refine Ends.iteIffThen (LightTernaryRank.digitAt N m j=2) (fun he => ?_) (fun hn => ?_) ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hr,hdigitEq,LightTernaryCodes.digitTime] <;> first | omega | (ring_nf; omega)) | omega | (simp [hr,hdigitEq,LightTernaryCodes.digitTime] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => (focus
                      try have := Std.space_le (by assumption)
                      try have := Std.const_le (by assumption)
                      simp [Limits.Addr, abs_le, -abs_mul, hr,hdigitEq,LightTernaryCodes.digitTime] <;> omega)
      all_goals (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_))
    · have hcost : digitCost (LightTernaryRank.digitAt N m j)=3413539902549447179746664 := by simp [digitCost,he]
      (focus
        (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
        refine Ends.storeToThen (caps+j) (digitCost (LightTernaryRank.digitAt N m j) : ℕ) ?_ ?_ ?_
        on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hr,hdigitEq,hcost,LightTernaryCodes.digitTime] <;> first | omega | (ring_nf; omega)) | omega | (simp [hr,hdigitEq,hcost,LightTernaryCodes.digitTime] <;> first | omega | (ring_nf; omega)))
        on_goal -1 => (focus
                        try have := Std.space_le (by assumption)
                        try have := Std.const_le (by assumption)
                        simp [Limits.Addr, abs_le, -abs_mul, hr,hdigitEq,hcost,LightTernaryCodes.digitTime] <;> omega)
        try with_unfolding_none refine Ends.skip ?_)
      (focus
        (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
        refine Ends.storeToThen (active+j) (1 : ℕ) ?_ ?_ ?_
        on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightTernaryCodes.digitTime] <;> first | omega | (ring_nf; omega)) | omega | (simp [LightTernaryCodes.digitTime] <;> first | omega | (ring_nf; omega)))
        on_goal -1 => (focus
                        try have := Std.space_le (by assumption)
                        try have := Std.const_le (by assumption)
                        simp [Limits.Addr, abs_le, -abs_mul, LightTernaryCodes.digitTime] <;> omega)
        try with_unfolding_none refine Ends.skip ?_)
      refine ⟨by simp,(2*(N-1-j) : ℕ),(2*(N-1-j)+1 : ℕ),r,
        Function.update (Function.update ν (caps+j) (digitCost (LightTernaryRank.digitAt N m j) : ℤ)) (active+j) 1,?_,?_,?_,?_⟩
      · simp [update_frame_setLocal]
      · intro x hx
        simp only [Function.update_of_ne (by omega : x≠active+j),Function.update_of_ne (by omega : x≠caps+j)]
        exact H x hx
      · intro i hi
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | he
        · rw [Function.update_of_ne (by omega : caps+i≠active+j),Function.update_of_ne (by omega : caps+i≠caps+j)]
          exact hcapsRead i hi
        · subst i
          simp [Function.update_of_ne (by omega : caps+j≠active+j)]
      · intro i hi
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | he
        · rw [Function.update_of_ne (by omega : active+i≠active+j),Function.update_of_ne (by omega : active+i≠caps+j)]
          exact hactiveRead i hi
        · subst i
          simp
    · have hcost : digitCost (LightTernaryRank.digitAt N m j)=1705524319087108937388754*LightTernaryRank.digitAt N m j := by simp [digitCost,hn]
      have hprod : (1705524319087108937388754 : ℤ)*(LightTernaryRank.digitAt N m j : ℤ)≤lim.word := by
        change LightTernaryRank.digitAt N m j≤2 at hdigitBound
        omega
      (focus
        (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
        refine Ends.storeToThen (caps+j) (digitCost (LightTernaryRank.digitAt N m j) : ℕ) ?_ ?_ ?_
        on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hr,hdigitEq,hcost,LightTernaryCodes.digitTime] <;> first | omega | (ring_nf; omega)) | omega | (simp [hr,hdigitEq,hcost,LightTernaryCodes.digitTime] <;> first | omega | (ring_nf; omega)))
        on_goal -1 => (focus
                        try have := Std.space_le (by assumption)
                        try have := Std.const_le (by assumption)
                        simp [Limits.Addr, abs_le, -abs_mul, hr,hdigitEq,hcost,LightTernaryCodes.digitTime] <;> omega)
        try with_unfolding_none refine Ends.skip ?_)
      (focus
        (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
        refine Ends.storeToThen (active+j) (1 : ℕ) ?_ ?_ ?_
        on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightTernaryCodes.digitTime] <;> first | omega | (ring_nf; omega)) | omega | (simp [LightTernaryCodes.digitTime] <;> first | omega | (ring_nf; omega)))
        on_goal -1 => (focus
                        try have := Std.space_le (by assumption)
                        try have := Std.const_le (by assumption)
                        simp [Limits.Addr, abs_le, -abs_mul, LightTernaryCodes.digitTime] <;> omega)
        try with_unfolding_none refine Ends.skip ?_)
      refine ⟨by simp,(2*(N-1-j) : ℕ),(2*(N-1-j)+1 : ℕ),r,
        Function.update (Function.update ν (caps+j) (digitCost (LightTernaryRank.digitAt N m j) : ℤ)) (active+j) 1,?_,?_,?_,?_⟩
      · simp [update_frame_setLocal]
      · intro x hx
        simp only [Function.update_of_ne (by omega : x≠active+j),Function.update_of_ne (by omega : x≠caps+j)]
        exact H x hx
      · intro i hi
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | he
        · rw [Function.update_of_ne (by omega : caps+i≠active+j),Function.update_of_ne (by omega : caps+i≠caps+j)]
          exact hcapsRead i hi
        · subst i
          simp [Function.update_of_ne (by omega : caps+j≠active+j)]
      · intro i hi
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | he
        · rw [Function.update_of_ne (by omega : active+i≠active+j),Function.update_of_ne (by omega : active+i≠caps+j)]
          exact hactiveRead i hi
        · subst i
          simp
  case done =>
    rintro _ _ ⟨lo,hi,dig,ν,rfl,H,hcapsRead,hactiveRead⟩
    exact ⟨hcapsRead,hactiveRead,H⟩
  case bound =>
    rintro j _ hj _ ⟨lo,hi,dig,ν,rfl,H,hcapsRead,hactiveRead⟩
    (focus
      try have := Std.space_le (by assumption)
      try have := Std.const_le (by assumption)
      simp [Limits.Addr, abs_le, -abs_mul] <;> omega)

end ThreeSum.LightWeightedNearDigits
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


