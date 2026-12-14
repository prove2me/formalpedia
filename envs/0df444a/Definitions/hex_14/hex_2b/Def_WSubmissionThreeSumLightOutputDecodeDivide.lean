-- Prove2me | Definitions.hex_14.hex_2b.Def_WSubmissionThreeSumLightOutputDecodeDivide
-- name    : WSubmissionThreeSumLightOutputDecodeDivide
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T07:24:54.422185+00:00
-- url     : https://prove2.me/theorems/142b0161-05f2-5db7-b831-37b7f3cc3672
-- title:
--   W module Submission.ThreeSum.LightOutputDecodeDivide
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_2c.hex_e0.Def_WSubmissionThreeSumApspLangLibEmod
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/-!
# Binary quotient for physical output indices

The existing checked doubling table is reused. During descending
subtraction this routine also accumulates the quotient bits, so its time
is logarithmic in the numerator rather than linear in the quotient.
-/

namespace ThreeSum.LightOutputDecodeDivide

open Light Light.Emod

set_option maxHeartbeats 1800000
set_option maxRecDepth 7000

abbrev Quotient : ℕ := 6

def reduceRound : Stmt :=
  .set Count (v Count -' k 1) ;;
  .set Quotient (k 2 *' v Quotient) ;;
  .ite (M (v Free +' v Count) ≤' v Rest)
    (.set Rest (v Rest -' M (v Free +' v Count)) ;;
      .set Quotient (v Quotient +' k 1)) .skip

def reduce : Stmt := .while (k 0 <' v Count) reduceRound

def body : Stmt :=
  .set Rest (v Arg) ;;
  .set Count (k 0) ;;
  .set Mult (v Modulus) ;;
  emodTable ;;
  .set Quotient (k 0) ;;
  reduce ;;
  .set Arg (v Quotient)

def time (a Mo : ℕ) : ℕ := 80*emodRounds a Mo+100
def budget (V : ℕ) : ℕ := 100*(Nat.log 2 (V+1)+2)

variable {lim : Limits} {P : Program} {d : ℕ} {μ ν : ℕ → ℤ} {a Mo V fr : ℕ}

theorem reduce_ends (F : Pre lim Mo V fr) (haV : a ≤ V) {t : ℤ}
    (tab : Table μ ν Mo fr (emodRounds a Mo)) :
    Ends lim P d reduce ⟨frame [a,Mo,fr,a,emodRounds a Mo,t,0],ν⟩
      (60*emodRounds a Mo+4)
      (fun σ => σ = ⟨frame [a,Mo,fr,(a%Mo : ℕ),0,t,(a/Mo : ℕ)],ν⟩) := by
  (obtain ⟨⟩ := id F)
  have hK := emodRounds_le haV (M := Mo)
  have hgt : a < Mo*2^(emodRounds a Mo) := not_le.mp fun h =>
    absurd ((mul_two_pow_le_iff F.mod_pos).mp h) (lt_irrefl _)
  refine Ends.whileConst (fun i σ => ∃ r q : ℕ,
    σ = ⟨frame [a,Mo,fr,r,(emodRounds a Mo-i : ℕ),t,q],ν⟩ ∧
      r < Mo*2^(emodRounds a Mo-i) ∧ a=q*(Mo*2^(emodRounds a Mo-i))+r)
    (emodRounds a Mo) reduceRound.blockCost ?start ?round ?done
    (by simp [reduceRound]; omega)
  case start => exact ⟨a,0,by simp,by simpa using hgt,by simp⟩
  case done =>
    rintro _ ⟨r,q,rfl,hr,haq⟩
    rw [Nat.sub_self] at hr haq ⊢
    simp only [pow_zero,Nat.mul_one] at hr haq
    have hq : a/Mo=q := by
      rw [haq,Nat.add_comm,Nat.add_mul_div_right _ _ F.mod_pos,Nat.div_eq_of_lt hr,Nat.zero_add]
    have hr' : a%Mo=r := by
      have hh := Nat.div_add_mod a Mo
      rw [hq] at hh
      nlinarith
    exact ⟨by simp; omega,by simp,by rw [hq,hr']; rfl⟩
  case round =>
    rintro i _ hi ⟨r,q,rfl,hr,haq⟩
    obtain ⟨c,hc⟩ : ∃ c, emodRounds a Mo-i=c+1 := ⟨emodRounds a Mo-i-1,by omega⟩
    rw [show emodRounds a Mo-(i+1)=c by omega]
    rw [hc] at hr haq ⊢
    have hcell : ν (fr+c)=((Mo*2^c : ℕ) : ℤ) := tab.1 c (by omega)
    have hmle : Mo*2^c ≤ a := (mul_two_pow_le_iff F.mod_pos).mpr (by omega)
    have hqle : q ≤ a := by
      have hp : 0 < Mo*2^(c+1) := Nat.mul_pos F.mod_pos (Nat.two_pow_pos _)
      have hm := Nat.le_mul_of_pos_right q hp
      omega
    have hrle : r ≤ a := by omega
    have hdouble : Mo*2^(c+1)=Mo*2^c+Mo*2^c := by ring
    rw [hdouble] at hr haq
    generalize Mo*2^c=m at hr haq hcell hmle ⊢
    refine ⟨by (focus
                 try have := Std.space_le (by assumption)
                 try have := Std.const_le (by assumption)
                 simp [Limits.Addr, abs_le, -abs_mul] <;> omega),by (focus
                               try have := Std.space_le (by assumption)
                               try have := Std.const_le (by assumption)
                               simp [Limits.Addr, abs_le, -abs_mul] <;> omega),?_⟩
    unfold reduceRound
    (focus
      (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
      refine Ends.setToThen (c : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => (focus
                      try have := Std.space_le (by assumption)
                      try have := Std.const_le (by assumption)
                      simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    (focus
      (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
      refine Ends.setToThen (2*q : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => (focus
                      try have := Std.space_le (by assumption)
                      try have := Std.const_le (by assumption)
                      simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    refine Ends.iteLast (fun h => ?_) (fun h => ?_)
    · have hmr : m ≤ r := by simp [hcell] at h; omega
      (focus
        (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
        refine Ends.setToThen (r-m : ℕ) ?_ ?_ ?_
        on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hcell] <;> first | omega | (ring_nf; omega)) | omega | (simp [hcell] <;> first | omega | (ring_nf; omega)))
        on_goal -1 => (focus
                        try have := Std.space_le (by assumption)
                        try have := Std.const_le (by assumption)
                        simp [Limits.Addr, abs_le, -abs_mul, hcell] <;> omega)
        try with_unfolding_none refine Ends.skip ?_)
      (focus
        (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
        refine Ends.setToThen (2*q+1 : ℕ) ?_ ?_ ?_
        on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
        on_goal -1 => (focus
                        try have := Std.space_le (by assumption)
                        try have := Std.const_le (by assumption)
                        simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
        try with_unfolding_none refine Ends.skip ?_)
      refine ⟨r-m,2*q+1,rfl,by omega,?_⟩
      have hs := Nat.sub_add_cancel hmr
      nlinarith
    · have hrm : r < m := by simp [hcell] at h; omega
      exact Ends.skip ⟨r,2*q,rfl,hrm,by nlinarith⟩

theorem meets {pMain : ℕ} (hmain : P[pMain]? = some body)
    (F : Pre lim Mo V fr) (haV : a ≤ V) :
    Meets lim P pMain d [a,Mo,fr] μ (time a Mo)
      (fun q ν => q = ((a/Mo : ℕ) : ℤ) ∧ Kept μ ν fr) := by
  (obtain ⟨⟩ := id F)
  have hquot : a/Mo ≤ a := Nat.div_le_self _ _
  apply Meets.of_body hmain
  unfold body time
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (a : ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (0 : ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (Mo : ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  refine Ends.next _ ((Light.Emod.table_ends (P := P) (d := d) (μ := μ)
    (x := (a : ℤ)) F haV).mono le_rfl ?_)
  rintro _ ⟨ν,rfl,tab⟩
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (0 : ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  refine Ends.next _ ((reduce_ends (P := P) (d := d) F haV tab).mono le_rfl ?_)
  rintro _ rfl
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (a/Mo : ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  exact ⟨rfl,tab.2⟩

theorem time_le_budget {a Mo V : ℕ} (ha : a ≤ V) : time a Mo ≤ budget V := by
  have hh := emodRounds_le ha (M := Mo)
  unfold time budget
  omega

theorem bounded_meets {pMain : ℕ} (hmain : P[pMain]? = some body)
    (F : Pre lim Mo V fr) (haV : a ≤ V) :
    Meets lim P pMain d [a,Mo,fr] μ (budget V)
      (fun q ν => q = ((a/Mo : ℕ) : ℤ) ∧ Kept μ ν fr) :=
  (meets hmain F haV).mono_time (time_le_budget haV)

def program : Program := [body]

theorem program_meets (F : Pre lim Mo V fr) (haV : a ≤ V) :
    Meets lim program 0 d [a,Mo,fr] μ (budget V)
      (fun q ν => q = ((a/Mo : ℕ) : ℤ) ∧ Kept μ ν fr) := bounded_meets rfl F haV

end ThreeSum.LightOutputDecodeDivide
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


