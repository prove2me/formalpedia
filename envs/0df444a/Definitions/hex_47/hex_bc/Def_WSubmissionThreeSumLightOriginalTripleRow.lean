-- Prove2me | Definitions.hex_47.hex_bc.Def_WSubmissionThreeSumLightOriginalTripleRow
-- name    : WSubmissionThreeSumLightOriginalTripleRow
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T20:26:15.206042+00:00
-- url     : https://prove2.me/theorems/47bc3486-2187-57bd-b40b-6d9e7cbcec63
-- title:
--   W module Submission.ThreeSum.LightOriginalTripleRow
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_6b.hex_c0.Def_WSubmissionThreeSumBruteTripleIndex
import Definitions.hex_b9.hex_01.Def_WSubmissionThreeSumLightColorParameters
import Definitions.hex_6a.hex_7b.Def_WSubmissionThreeSumApspLangRegions
import Definitions.hex_ba.hex_ac.Def_WSubmissionThreeSumApspLangTactics
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/-! # Execute one exact original-position triple test -/

namespace ThreeSum.LightOriginalTripleRow

open Light BruteTripleIndex

set_option maxHeartbeats 1800000
set_option maxRecDepth 10000

def body (pDivide : ℕ) : Stmt :=
  .call pDivide [v 2,v 1] 3 ;;
  .call pDivide [v 3,v 1] 4 ;;
  .set 5 (v 3 -' v 4 *' v 1) ;;
  .set 6 (v 2 -' v 3 *' v 1) ;;
  .set 7 (M (v 0 +' v 4)) ;;
  .set 8 (M (v 0 +' v 5)) ;;
  .set 9 (M (v 0 +' v 6)) ;;
  .set 10 (v 7 +' v 8 +' v 9) ;;
  .ite (v 4 =' v 5) (.set 0 (k 0))
    (.ite (v 4 =' v 6) (.set 0 (k 0))
      (.ite (v 5 =' v 6) (.set 0 (k 0))
        (.ite (v 10 =' k 0) (.set 0 (k 1)) (.set 0 (k 0)))))

def time (n : ℕ) : ℕ := 20*(n*n+n)+500
def word (n U : ℕ) : ℕ := n^3+3*U+n+20

variable {lim : Limits} {P : Program}

theorem meets {pMain pDivide src n t U d : ℕ} (x : Fin n → ℤ) (μ : ℕ → ℤ)
    (hp : P[pMain]?=some (body pDivide)) (hdivide : P[pDivide]?=some LightSmallDivide.body)
    (hn : 0 < n) (ht : t < n^3)
    (hw : (lim.space : ℤ) ≤ lim.word) (hspace : src+n ≤ lim.space)
    (hword : (word n U : ℤ) ≤ lim.word) (hd : d < lim.depth)
    (hread : ∀ i : Fin n, μ (src+i.val)=x i) (hbound : ∀ i, |x i| ≤ (U : ℤ)) :
    Meets lim P pMain d [src,n,t] μ (time n)
      (fun result ν => (result=0 ∨ result=1) ∧
        (result=1 ↔ witness x hn ht) ∧ ν=μ) := by
  have hb := bounds hn ht
  let a : Fin n := ⟨first n t,hb.1⟩
  let b : Fin n := ⟨second n t,hb.2.1⟩
  let c : Fin n := ⟨third n t,hb.2.2⟩
  have hwit : witness x hn ht ↔ a≠b ∧ a≠c ∧ b≠c ∧ x a+x b+x c=0 := Iff.rfl
  have hs (i : ℕ) (hi : i ≤ word n U) : (i : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr hi).trans hword
  have hqBound : t/n < n*n := (Nat.div_lt_iff_lt_mul hn).mpr (by
    simpa only [pow_succ,pow_zero,one_mul] using ht)
  have hqle : t/n ≤ t := Nat.div_le_self _ _
  have hale : t/n/n ≤ t := (Nat.div_le_self _ _).trans hqle
  have hprodq : (t : ℤ)/(n : ℤ)*(n : ℤ) ≤ lim.word := by
    have hh := (Nat.div_mul_le_self t n).trans (by unfold word; omega : t ≤ word n U)
    exact (by exact_mod_cast hh : (t : ℤ)/(n : ℤ)*(n : ℤ) ≤ (word n U : ℤ)).trans hword
  have hproda : (t : ℤ)/(n : ℤ)/(n : ℤ)*(n : ℤ) ≤ lim.word := by
    have hh := (Nat.div_mul_le_self (t/n) n).trans (by unfold word; omega : t/n ≤ word n U)
    exact (by exact_mod_cast hh : (t : ℤ)/(n : ℤ)/(n : ℤ)*(n : ℤ) ≤ (word n U : ℤ)).trans hword
  have hprodq0 : (0 : ℤ) ≤ (t : ℤ)/(n : ℤ)*(n : ℤ) := by positivity
  have hproda0 : (0 : ℤ) ≤ (t : ℤ)/(n : ℤ)/(n : ℤ)*(n : ℤ) := by positivity
  have hj : (t : ℤ)/(n : ℤ)-(t : ℤ)/(n : ℤ)/(n : ℤ)*(n : ℤ)=(second n t : ℤ) := by
    simpa only [second,Int.natCast_ediv,Int.natCast_emod] using LightColorParameters.remainder (t/n) n
  have hk : (t : ℤ)-(t : ℤ)/(n : ℤ)*(n : ℤ)=(third n t : ℤ) := by
    simpa only [third,Int.natCast_ediv,Int.natCast_emod] using LightColorParameters.remainder t n
  have hA := abs_le.mp (hbound a)
  have hB := abs_le.mp (hbound b)
  have hC := abs_le.mp (hbound c)
  have hleft : |x a+x b| ≤ lim.word := by
    have hh := hs (2*U) (by unfold word; omega)
    push_cast at hh
    exact abs_le.mpr ⟨by omega,by omega⟩
  have hsum : |x a+x b+x c| ≤ lim.word := by
    have hh := hs (3*U) (by unfold word; omega)
    push_cast at hh
    exact abs_le.mpr ⟨by omega,by omega⟩
  have hleftSigned := abs_le.mp hleft
  have hsumSigned := abs_le.mp hsum
  have haWord := (hbound a).trans (hs U (by unfold word; omega))
  have hbWord := (hbound b).trans (hs U (by unfold word; omega))
  have hcWord := (hbound c).trans (hs U (by unfold word; omega))
  have haSigned := abs_le.mp haWord
  have hbSigned := abs_le.mp hbWord
  have hcSigned := abs_le.mp hcWord
  have hreadA := hread a
  have hreadB := hread b
  have hreadC := hread c
  apply Meets.of_body hp
  unfold body time
  have hq := (LightSmallDivide.meets (d := d+1) (a := t) (b := n) hdivide μ
    (hs _ (by unfold word; omega))).mono_time
      (show LightSmallDivide.time t n ≤ 20*(n*n)+40 by unfold LightSmallDivide.time; omega)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (hq _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (hq) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
    on_goal -1 => (rintro q ν₁ ⟨hq,hν₁⟩ <;> try with_unfolding_none refine Ends.skip ?_))
  subst ν₁
  have hqI : q=(t : ℤ)/(n : ℤ) := by simpa only [Int.natCast_ediv] using hq
  have hi := (LightSmallDivide.meets (d := d+1) (a := t/n) (b := n) hdivide μ
    (hs _ (by unfold word; omega))).mono_time
      (show LightSmallDivide.time (t/n) n ≤ 20*n+40 by unfold LightSmallDivide.time; dsimp [first] at hb; omega)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (hi _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (hi) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hq] <;> first | omega | (ring_nf; omega)) | omega | (simp [hq] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, hq] <;> omega)
    on_goal -1 => (rintro i ν₂ ⟨hi,hν₂⟩ <;> try with_unfolding_none refine Ends.skip ?_))
  subst ν₂
  have hiI : i=(t : ℤ)/(n : ℤ)/(n : ℤ) := by simpa only [Int.natCast_ediv] using hi
  have hi' : i=(first n t : ℤ) := hi
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (second n t : ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hqI,hiI,hj] <;> first | omega | (ring_nf; omega)) | omega | (simp [hqI,hiI,hj] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, hqI,hiI,hj] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (third n t : ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hqI,hk] <;> first | omega | (ring_nf; omega)) | omega | (simp [hqI,hk] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, hqI,hk] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (x a) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hi',hreadA,a] <;> first | omega | (ring_nf; omega)) | omega | (simp [hi',hreadA,a] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, hi',hreadA,a] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (x b) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hreadB,b] <;> first | omega | (ring_nf; omega)) | omega | (simp [hreadB,b] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, hreadB,b] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (x c) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hreadC,c] <;> first | omega | (ring_nf; omega)) | omega | (simp [hreadC,c] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, hreadC,c] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (x a+x b+x c) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.iteIffThen ((first n t : ℤ)=(second n t : ℤ)) (fun hAB => ?_) (fun hNAB => ?_) ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hi'] <;> first | omega | (ring_nf; omega)) | omega | (simp [hi'] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, hi'] <;> omega)
    all_goals (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_))
  · have hab : a=b := Fin.ext (by exact_mod_cast hAB)
    (focus
      (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
      refine Ends.setToThen (0 : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => (focus
                      try have := Std.space_le (by assumption)
                      try have := Std.const_le (by assumption)
                      simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    exact ⟨by simp,by simp [hwit,hab],rfl⟩
  · have hab : a≠b := by intro hh; apply hNAB; exact_mod_cast congrArg Fin.val hh
    (focus
      (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
      refine Ends.iteIffThen ((first n t : ℤ)=(third n t : ℤ)) (fun hAC => ?_) (fun hNAC => ?_) ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hi'] <;> first | omega | (ring_nf; omega)) | omega | (simp [hi'] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => (focus
                      try have := Std.space_le (by assumption)
                      try have := Std.const_le (by assumption)
                      simp [Limits.Addr, abs_le, -abs_mul, hi'] <;> omega)
      all_goals (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_))
    · have hac : a=c := Fin.ext (by exact_mod_cast hAC)
      (focus
        (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
        refine Ends.setToThen (0 : ℕ) ?_ ?_ ?_
        on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
        on_goal -1 => (focus
                        try have := Std.space_le (by assumption)
                        try have := Std.const_le (by assumption)
                        simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
        try with_unfolding_none refine Ends.skip ?_)
      exact ⟨by simp,by simp [hwit,hac],rfl⟩
    · have hac : a≠c := by intro hh; apply hNAC; exact_mod_cast congrArg Fin.val hh
      (focus
        (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
        refine Ends.iteIffThen ((second n t : ℤ)=(third n t : ℤ)) (fun hBC => ?_) (fun hNBC => ?_) ?_ ?_
        on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
        on_goal -1 => (focus
                        try have := Std.space_le (by assumption)
                        try have := Std.const_le (by assumption)
                        simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
        all_goals (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_))
      · have hbc : b=c := Fin.ext (by exact_mod_cast hBC)
        (focus
          (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
          refine Ends.setToThen (0 : ℕ) ?_ ?_ ?_
          on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
          on_goal -1 => (focus
                          try have := Std.space_le (by assumption)
                          try have := Std.const_le (by assumption)
                          simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
          try with_unfolding_none refine Ends.skip ?_)
        exact ⟨by simp,by simp [hwit,hbc],rfl⟩
      · have hbc : b≠c := by intro hh; apply hNBC; exact_mod_cast congrArg Fin.val hh
        (focus
          (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
          refine Ends.iteIffThen (x a+x b+x c=0) (fun hz => ?_) (fun hnz => ?_) ?_ ?_
          on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
          on_goal -1 => (focus
                          try have := Std.space_le (by assumption)
                          try have := Std.const_le (by assumption)
                          simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
          all_goals (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_))
        · (focus
          (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
          refine Ends.setToThen (1 : ℕ) ?_ ?_ ?_
          on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
          on_goal -1 => (focus
                          try have := Std.space_le (by assumption)
                          try have := Std.const_le (by assumption)
                          simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
          try with_unfolding_none refine Ends.skip ?_)
          exact ⟨by simp,by simp [hwit,hab,hac,hbc,hz],rfl⟩
        · (focus
          (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
          refine Ends.setToThen (0 : ℕ) ?_ ?_ ?_
          on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
          on_goal -1 => (focus
                          try have := Std.space_le (by assumption)
                          try have := Std.const_le (by assumption)
                          simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
          try with_unfolding_none refine Ends.skip ?_)
          exact ⟨by simp,by simp [hwit,hab,hac,hbc,hnz],rfl⟩

def program : Program := [body 1,LightSmallDivide.body]

end ThreeSum.LightOriginalTripleRow
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


