-- Prove2me | Definitions.hex_0b.hex_c9.Def_WSubmissionWeightedLightCost
-- name    : WSubmissionWeightedLightCost
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T08:24:40.575258+00:00
-- url     : https://prove2.me/theorems/0bc9e68f-ae38-579b-9a6c-b66a3337fd29
-- title:
--   W module Submission.Weighted.LightCost
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_43.hex_a7.Def_WSubmissionWeightedBankEnumeration
import Definitions.hex_e0.hex_b9.Def_WSubmissionThreeSumTernaryCodeSemantics
import Definitions.hex_6a.hex_7b.Def_WSubmissionThreeSumApspLangRegions
import Definitions.hex_53.hex_1b.Def_WSubmissionThreeSumLightSubsetAddress
import Definitions.hex_51.hex_53.Def_WSubmissionThreeSumTernaryBank
import Definitions.hex_48.hex_86.Def_WSubmissionThreeSumTernaryJointType
import Definitions.hex_da.hex_1a.Def_WSubmissionWeightedEnumeration
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
/-
Adapted from c0ldzy17/Joshua Wharton, proof-factory/3sum-bound,
commit 8af82141280754b0c46d3dacb926426265da6f99. Apache-2.0.
Local change: cache digit costs (0,1705524319087108937388754,3413539902549447179746664); ordinary algebraic rank unchanged.
-/

/-! # Actual rank computation from a canonical compressed address -/

namespace ThreeSum.LightWeightedCost
set_option maxRecDepth 20000
set_option maxHeartbeats 5000000
open ThreeSum.WeightedEnumeration

open Light Finset ThreeSum.TernaryJointType ThreeSum.TernaryBank
open ThreeSum.TernaryCodeSemantics ThreeSum.LightSubsetAddress

def digitAt (N m i : ℕ) : ℕ := LightTernaryCodes.digit (2*N)
  (2*(N-1-i)) (2*(N-1-i)+1) m

def partialCost (N m j : ℕ) : ℕ := ∑ i ∈ range j, digitCost (digitAt N m i)

theorem partialCost_succ (N m j : ℕ) :
    partialCost N m (j+1)=partialCost N m j+digitCost (digitAt N m j) := sum_range_succ _ _

theorem partialCost_le (N m j : ℕ) : partialCost N m j ≤ 3413539902549447179746664*j := by
  unfold partialCost
  calc
    _ ≤ ∑ _i ∈ range j, 3413539902549447179746664 := by
      apply sum_le_sum
      intro i hi
      have hd := LightTernaryCodes.digit_le_two (2*N) (2*(N-1-i)) (2*(N-1-i)+1) m
      change digitCost (digitAt N m i)≤3413539902549447179746664
      have hh : digitAt N m i≤2 := hd
      interval_cases hh' : digitAt N m i <;> norm_num [digitCost]
    _ = 3413539902549447179746664*j := by simp; omega

theorem partialCost_address {N : ℕ} (w : TritWord N) : partialCost N (address w) N=WeightedBankEnumeration.cacheCost w := by
  unfold partialCost WeightedBankEnumeration.cacheCost WeightedCache.cost
  rw [← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro i hi
  rw [show digitAt N (address w) i.val=(w i).val from digit_eq w i]
  exact WeightedBankEnumeration.digitCost_eq (w i)

def roundBody (pDigit : ℕ) : Stmt :=
  .set 5 (k 2 *' (v 0 -' k 1 -' v 4)) ;;
  .call pDigit [k 2 *' v 0,v 5,v 5 +' k 1,v 1,v 2] 6 ;;
  .ite (v 6 =' k 2) (.set 3 (v 3 +' k 3413539902549447179746664)) (.set 3 (v 3 +' k 1705524319087108937388754 *' v 6))

def body (pDigit : ℕ) : Stmt :=
  .set 3 (k 0) ;; .for 4 (v 0) (roundBody pDigit) ;; .set 0 (v 3)

def time (N : ℕ) : ℕ := N*(LightTernaryCodes.digitTime (2*N)+200)+100

def Inv (N m powers : ℕ) (μ : ℕ → ℤ) (j : ℕ) (σ : State) : Prop :=
  ∃ lo res : ℤ, σ=⟨frame [N,m,powers,partialCost N m j,j,lo,res],μ⟩

variable {lim : Limits} {P : Program}

theorem meets {pMain pDigit pErase N m powers d : ℕ}
    (hmain : P[pMain]?=some (body pDigit))
    (hdigit : P[pDigit]?=some (LightTernaryCodes.digitBody pErase))
    (herase : P[pErase]?=some (LightMaskErase.body pErase))
    (μ : ℕ → ℤ) (hw : (lim.space : ℤ) ≤ lim.word)
    (hspace : powers+(2*N+1) ≤ lim.space)
    (hword : ((2^(2*N+1) : ℕ) : ℤ) ≤ lim.word)
    (hscalar : ((3413539902549447179746664*N+3413539902549447179746924 : ℕ) : ℤ) ≤ lim.word)
    (hpowers : Powers μ powers (2*N)) (hm : m < 2^(2*N))
    (hdepth : d+2*N+2 ≤ lim.depth) :
    Meets lim P pMain d [N,m,powers] μ (time N)
      (fun r ν => r=(partialCost N m N : ℤ) ∧ ν=μ) := by
  have hnword : (N : ℤ) ≤ lim.word := by omega
  have htwoword : (2 : ℤ) ≤ lim.word := by omega
  apply Meets.of_body hmain
  unfold body time
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (0) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  refine Ends.pieceThen (Ends.for (T := N*(LightTernaryCodes.digitTime (2*N)+190)+20)
    (Q := Inv N m powers μ N) (Inv N m powers μ) N
    (LightTernaryCodes.digitTime (2*N)+170) ?_ ?_ ?_ ?_ (hT := by (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega))))) ?_
  · refine ⟨0,0,?_⟩
    simp only [partialCost,sum_range_zero,update_frame_setLocal]
    change State.mk (frame [(N : ℤ),m,powers,0,0]) μ =
      State.mk (frame ([(N : ℤ),m,powers,0,0] ++ List.replicate 2 0)) μ
    exact congrArg (fun loc => State.mk loc μ)
      (frame_append_zeros [(N : ℤ),m,powers,0,0] 2).symm
  · rintro j _ hj _ ⟨lo,res,rfl⟩
    let lowJ := 2*(N-1-j)
    have hlo : lowJ < 2*N := by dsimp [lowJ]; omega
    have hhi : lowJ+1 < 2*N := by dsimp [lowJ]; omega
    have hlowWord : (lowJ : ℤ) ≤ lim.word := by omega
    have hhighWord : ((lowJ+1 : ℕ) : ℤ) ≤ lim.word := by omega
    have hcast : 2*((N : ℤ)-1-(j : ℤ))=(lowJ : ℤ) := by dsimp [lowJ]; omega
    have hcall := LightTernaryCodes.digit_meets (d := d+1) hdigit herase μ hw
      hspace hword hpowers (Nat.le_of_lt hlo) (Nat.le_of_lt hhi) hm (by omega) htwoword
    have hsum := partialCost_le N m (j+1)
    have hsumWord : ((partialCost N m (j+1) : ℕ) : ℤ) ≤ lim.word := by omega
    have hsumCast : (partialCost N m j : ℤ)+(digitCost (digitAt N m j) : ℤ)=(partialCost N m (j+1) : ℤ) := by
      rw [partialCost_succ,Nat.cast_add]
    unfold roundBody
    (focus
      (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
      refine Ends.setToThen (lowJ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hcast] <;> first | omega | (ring_nf; omega)) | omega | (simp [hcast] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => (focus
                      try have := Std.space_le (by assumption)
                      try have := Std.const_le (by assumption)
                      simp [Limits.Addr, abs_le, -abs_mul, hcast] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    (focus
      (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
      first | refine Ends.callToThen (hcall _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (hcall) ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hcast,LightTernaryCodes.digitTime] <;> first | omega | (ring_nf; omega)) | omega | (simp [hcast,LightTernaryCodes.digitTime] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => (focus
                      try have := Std.space_le (by assumption)
                      try have := Std.const_le (by assumption)
                      simp [Limits.Addr, abs_le, -abs_mul, hcast,LightTernaryCodes.digitTime] <;> omega)
      on_goal -1 => (rintro result ν ⟨hr,hmem⟩ <;> try with_unfolding_none refine Ends.skip ?_))
    subst ν
    have hres : result=(digitAt N m j : ℤ) := by simpa [digitAt,lowJ] using hr
    have hDigitBound : digitAt N m j≤2 := LightTernaryCodes.digit_le_two _ _ _ _
    (focus
      (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
      refine Ends.iteIffThen (digitAt N m j=2) (fun he => ?_) (fun hn => ?_) ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hres] <;> first | omega | (ring_nf; omega)) | omega | (simp [hres] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => (focus
                      try have := Std.space_le (by assumption)
                      try have := Std.const_le (by assumption)
                      simp [Limits.Addr, abs_le, -abs_mul, hres] <;> omega)
      all_goals (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_))
    · have hcost : digitCost (digitAt N m j)=3413539902549447179746664 := by simp [digitCost,he]
      (focus
        (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
        refine Ends.setToThen (partialCost N m (j+1) : ℕ) ?_ ?_ ?_
        on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hres,hsumCast,hcost] <;> first | omega | (ring_nf; omega)) | omega | (simp [hres,hsumCast,hcost] <;> first | omega | (ring_nf; omega)))
        on_goal -1 => (focus
                        try have := Std.space_le (by assumption)
                        try have := Std.const_le (by assumption)
                        simp [Limits.Addr, abs_le, -abs_mul, hres,hsumCast,hcost] <;> omega)
        try with_unfolding_none refine Ends.skip ?_)
      constructor
      · simp [update_frame_setLocal]
      · refine ⟨lowJ,result,?_⟩
        simp [Inv,update_frame_setLocal,Nat.cast_add]
    · have hcost : digitCost (digitAt N m j)=1705524319087108937388754*digitAt N m j := by simp [digitCost,hn]
      have hmul : (1705524319087108937388754 : ℤ)*(digitAt N m j : ℤ)≤lim.word := by omega
      (focus
        (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
        refine Ends.setToThen (partialCost N m (j+1) : ℕ) ?_ ?_ ?_
        on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hres,hsumCast,hcost] <;> first | omega | (ring_nf; omega)) | omega | (simp [hres,hsumCast,hcost] <;> first | omega | (ring_nf; omega)))
        on_goal -1 => (focus
                        try have := Std.space_le (by assumption)
                        try have := Std.const_le (by assumption)
                        simp [Limits.Addr, abs_le, -abs_mul, hres,hsumCast,hcost] <;> omega)
        try with_unfolding_none refine Ends.skip ?_)
      constructor
      · simp [update_frame_setLocal]
      · refine ⟨lowJ,result,?_⟩
        simp [Inv,update_frame_setLocal,Nat.cast_add]
  · intro σ hc hI
    exact hI
  · rintro j _ hj _ ⟨lo,res,rfl⟩
    (focus
      try have := Std.space_le (by assumption)
      try have := Std.const_le (by assumption)
      simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
  · rintro σ ⟨lo,res,rfl⟩
    have hsum := partialCost_le N m N
    have hsumWord : (partialCost N m N : ℤ) ≤ lim.word := by omega
    (focus
      (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
      refine Ends.setToThen (partialCost N m N : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => (focus
                      try have := Std.space_le (by assumption)
                      try have := Std.const_le (by assumption)
                      simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    exact ⟨rfl,rfl⟩

def program : Program :=
  [body 1,LightTernaryCodes.digitBody 2,LightMaskErase.body 2]

theorem program_meets {N m powers d : ℕ} (μ : ℕ → ℤ)
    (hw : (lim.space : ℤ) ≤ lim.word)
    (hspace : powers+(2*N+1) ≤ lim.space)
    (hword : ((2^(2*N+1) : ℕ) : ℤ) ≤ lim.word)
    (hscalar : ((3413539902549447179746664*N+3413539902549447179746924 : ℕ) : ℤ) ≤ lim.word)
    (hpowers : Powers μ powers (2*N)) (hm : m < 2^(2*N))
    (hdepth : d+2*N+2 ≤ lim.depth) :
    Meets lim program 0 d [N,m,powers] μ (time N)
      (fun r ν => r=(partialCost N m N : ℤ) ∧ ν=μ) :=
  meets rfl rfl rfl μ hw hspace hword hscalar hpowers hm hdepth

end ThreeSum.LightWeightedCost
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


