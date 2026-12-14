-- Prove2me | Definitions.hex_cb.hex_0d.Def_WSubmissionThreeSumLightTernaryCodes
-- name    : WSubmissionThreeSumLightTernaryCodes
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T08:10:20.381903+00:00
-- url     : https://prove2.me/theorems/cb0dafbf-ccdf-5845-a2a0-2b20feb4f29e
-- title:
--   W module Submission.ThreeSum.LightTernaryCodes
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_5a.hex_bc.Def_WSubmissionThreeSumLightMaskErase
import Definitions.hex_52.hex_d2.Def_WSubmissionThreeSumLightMaskBits
import Definitions.hex_6a.hex_7b.Def_WSubmissionThreeSumApspLangRegions
import Definitions.hex_53.hex_1b.Def_WSubmissionThreeSumLightSubsetAddress
import Definitions.hex_c4.hex_59.Def_WSubmissionThreeSumMaskErase
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/-!
# Actual lower-code computation for canonical two-bit trits

No interval of numeric codes is traversed. Two calls to the verified bit
deletion routine compute the zero digit code. The upper-bit deletion computes
the digit-one code. The original code serves as the clamped digit-two code.
-/

namespace ThreeSum.LightTernaryCodes

open Light ThreeSum.LightSubsetAddress ThreeSum.MaskErase

variable {lim : Limits} {P : Program}

def zeroCode (W low high m : ℕ) : ℕ := eraseMask W low (eraseMask W high m)

def oneCode (W high m : ℕ) : ℕ := eraseMask W high m

def digit (W low high m : ℕ) : ℕ :=
  LightMaskBits.bit W m low + LightMaskBits.bit W m high

theorem digit_le_two (W low high m : ℕ) : digit W low high m ≤ 2 := by
  have h0 := LightMaskBits.bit_le W m low
  have h1 := LightMaskBits.bit_le W m high
  unfold digit
  omega

def zeroBody (pErase : ℕ) : Stmt :=
  .call pErase [v 0,v 2,v 3,v 0,v 4] 5 ;;
  .call pErase [v 0,v 1,v 5,v 0,v 4] 0

def zeroTime (W : ℕ) : ℕ := 2*LightMaskErase.time W + 80

theorem zero_meets {pMain pErase W low high m powers d : ℕ}
    (hmain : P[pMain]? = some (zeroBody pErase))
    (herase : P[pErase]? = some (LightMaskErase.body pErase))
    (μ : ℕ → ℤ) (hw : (lim.space : ℤ) ≤ lim.word)
    (hspace : powers+(W+1) ≤ lim.space)
    (hword : ((2^(W+1) : ℕ) : ℤ) ≤ lim.word)
    (hpowers : Powers μ powers W)
    (hlow : low ≤ W) (hhigh : high ≤ W) (hm : m < 2^W)
    (hd : d+W+1 ≤ lim.depth) :
    Meets lim P pMain d [W,low,high,m,powers] μ (zeroTime W)
      (fun r μ' => r = (zeroCode W low high m : ℤ) ∧ μ' = μ) := by
  have hupper := LightMaskErase.meets herase μ hw hspace hword hpowers
    W high m le_rfl hhigh hm (d+1) (by omega)
  have hu : eraseMask W high m < 2^W := (eraseMask_le hm).trans_lt hm
  have hlower := LightMaskErase.meets herase μ hw hspace hword hpowers
    W low (eraseMask W high m) le_rfl hlow hu (d+1) (by omega)
  apply Meets.of_body hmain
  unfold zeroBody zeroTime
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (hupper _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (hupper) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightMaskErase.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [LightMaskErase.time] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, LightMaskErase.time] <;> omega)
    on_goal -1 => (rintro r1 μ1 ⟨hr1,hm1⟩ <;> try with_unfolding_none refine Ends.skip ?_))
  subst μ1
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (hlower _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (hlower) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hr1,LightMaskErase.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [hr1,LightMaskErase.time] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, hr1,LightMaskErase.time] <;> omega)
    on_goal -1 => (rintro r μ' ⟨hr,hm'⟩ <;> try with_unfolding_none refine Ends.skip ?_))
  exact ⟨hr,hm'⟩

def digitBody (pErase : ℕ) : Stmt :=
  .call pErase [v 0,v 1,v 3,v 0,v 4] 5 ;;
  .call pErase [v 0,v 2,v 3,v 0,v 4] 6 ;;
  .set 7 (k 0) ;;
  .ite (v 5 =' v 3) .skip (.set 7 (k 1)) ;;
  .ite (v 6 =' v 3) .skip (.set 7 (v 7 +' k 1)) ;;
  .set 0 (v 7)

def digitTime (W : ℕ) : ℕ := 2*LightMaskErase.time W + 130

theorem digit_meets {pMain pErase W low high m powers d : ℕ}
    (hmain : P[pMain]? = some (digitBody pErase))
    (herase : P[pErase]? = some (LightMaskErase.body pErase))
    (μ : ℕ → ℤ) (hw : (lim.space : ℤ) ≤ lim.word)
    (hspace : powers+(W+1) ≤ lim.space)
    (hword : ((2^(W+1) : ℕ) : ℤ) ≤ lim.word)
    (hpowers : Powers μ powers W)
    (hlow : low ≤ W) (hhigh : high ≤ W) (hm : m < 2^W)
    (hd : d+W+1 ≤ lim.depth) (htwo : 2 ≤ lim.word) :
    Meets lim P pMain d [W,low,high,m,powers] μ (digitTime W)
      (fun r μ' => r = (digit W low high m : ℤ) ∧ μ' = μ) := by
  have hlower := LightMaskErase.meets herase μ hw hspace hword hpowers
    W low m le_rfl hlow hm (d+1) (by omega)
  have hupper := LightMaskErase.meets herase μ hw hspace hword hpowers
    W high m le_rfl hhigh hm (d+1) (by omega)
  apply Meets.of_body hmain
  unfold digitBody digitTime
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (hlower _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (hlower) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightMaskErase.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [LightMaskErase.time] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, LightMaskErase.time] <;> omega)
    on_goal -1 => (rintro r0 μ0 ⟨hr0,hm0⟩ <;> try with_unfolding_none refine Ends.skip ?_))
  subst μ0
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (hupper _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (hupper) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightMaskErase.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [LightMaskErase.time] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, LightMaskErase.time] <;> omega)
    on_goal -1 => (rintro r1 μ1 ⟨hr1,hm1⟩ <;> try with_unfolding_none refine Ends.skip ?_))
  subst μ1
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (0) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightMaskErase.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [LightMaskErase.time] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, LightMaskErase.time] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.iteIffThen ((eraseMask W low m : ℤ) = (m : ℤ)) (fun he0 => ?_) (fun hn0 => ?_) ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hr0,LightMaskErase.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [hr0,LightMaskErase.time] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, hr0,LightMaskErase.time] <;> omega)
    all_goals (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_))
  · have hn0 : eraseMask W low m = m := by exact_mod_cast he0
    (focus
      (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
      refine Ends.iteIffThen ((eraseMask W high m : ℤ) = (m : ℤ)) (fun he1 => ?_) (fun hn1 => ?_) ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hr1,LightMaskErase.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [hr1,LightMaskErase.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => (focus
                      try have := Std.space_le (by assumption)
                      try have := Std.const_le (by assumption)
                      simp [Limits.Addr, abs_le, -abs_mul, hr1,LightMaskErase.time] <;> omega)
      all_goals (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_))
    · have hn1 : eraseMask W high m = m := by exact_mod_cast he1
      (focus
        (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
        refine Ends.setToThen (0) ?_ ?_ ?_
        on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightMaskErase.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [LightMaskErase.time] <;> first | omega | (ring_nf; omega)))
        on_goal -1 => (focus
                        try have := Std.space_le (by assumption)
                        try have := Std.const_le (by assumption)
                        simp [Limits.Addr, abs_le, -abs_mul, LightMaskErase.time] <;> omega)
        try with_unfolding_none refine Ends.skip ?_)
      exact ⟨by simp [digit,LightMaskBits.bit,hn0,hn1],rfl⟩
    · have hn1 : eraseMask W high m ≠ m := by
        intro h
        exact hn1 (by exact_mod_cast h)
      (focus
        (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
        refine Ends.setToThen (1) ?_ ?_ ?_
        on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightMaskErase.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [LightMaskErase.time] <;> first | omega | (ring_nf; omega)))
        on_goal -1 => (focus
                        try have := Std.space_le (by assumption)
                        try have := Std.const_le (by assumption)
                        simp [Limits.Addr, abs_le, -abs_mul, LightMaskErase.time] <;> omega)
        try with_unfolding_none refine Ends.skip ?_)
      (focus
        (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
        refine Ends.setToThen (1) ?_ ?_ ?_
        on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightMaskErase.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [LightMaskErase.time] <;> first | omega | (ring_nf; omega)))
        on_goal -1 => (focus
                        try have := Std.space_le (by assumption)
                        try have := Std.const_le (by assumption)
                        simp [Limits.Addr, abs_le, -abs_mul, LightMaskErase.time] <;> omega)
        try with_unfolding_none refine Ends.skip ?_)
      exact ⟨by simp [digit,LightMaskBits.bit,hn0,hn1],rfl⟩
  · have hn0 : eraseMask W low m ≠ m := by
      intro h
      exact hn0 (by exact_mod_cast h)
    (focus
      (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
      refine Ends.setToThen (1) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightMaskErase.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [LightMaskErase.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => (focus
                      try have := Std.space_le (by assumption)
                      try have := Std.const_le (by assumption)
                      simp [Limits.Addr, abs_le, -abs_mul, LightMaskErase.time] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    (focus
      (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
      refine Ends.iteIffThen ((eraseMask W high m : ℤ) = (m : ℤ)) (fun he1 => ?_) (fun hn1 => ?_) ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hr1,LightMaskErase.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [hr1,LightMaskErase.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => (focus
                      try have := Std.space_le (by assumption)
                      try have := Std.const_le (by assumption)
                      simp [Limits.Addr, abs_le, -abs_mul, hr1,LightMaskErase.time] <;> omega)
      all_goals (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_))
    · have hn1 : eraseMask W high m = m := by exact_mod_cast he1
      (focus
        (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
        refine Ends.setToThen (1) ?_ ?_ ?_
        on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightMaskErase.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [LightMaskErase.time] <;> first | omega | (ring_nf; omega)))
        on_goal -1 => (focus
                        try have := Std.space_le (by assumption)
                        try have := Std.const_le (by assumption)
                        simp [Limits.Addr, abs_le, -abs_mul, LightMaskErase.time] <;> omega)
        try with_unfolding_none refine Ends.skip ?_)
      exact ⟨by simp [digit,LightMaskBits.bit,hn0,hn1],rfl⟩
    · have hn1 : eraseMask W high m ≠ m := by
        intro h
        exact hn1 (by exact_mod_cast h)
      (focus
        (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
        refine Ends.setToThen (2) ?_ ?_ ?_
        on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightMaskErase.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [LightMaskErase.time] <;> first | omega | (ring_nf; omega)))
        on_goal -1 => (focus
                        try have := Std.space_le (by assumption)
                        try have := Std.const_le (by assumption)
                        simp [Limits.Addr, abs_le, -abs_mul, LightMaskErase.time] <;> omega)
        try with_unfolding_none refine Ends.skip ?_)
      (focus
        (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
        refine Ends.setToThen (2) ?_ ?_ ?_
        on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightMaskErase.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [LightMaskErase.time] <;> first | omega | (ring_nf; omega)))
        on_goal -1 => (focus
                        try have := Std.space_le (by assumption)
                        try have := Std.const_le (by assumption)
                        simp [Limits.Addr, abs_le, -abs_mul, LightMaskErase.time] <;> omega)
        try with_unfolding_none refine Ends.skip ?_)
      exact ⟨by simp [digit,LightMaskBits.bit,hn0,hn1],rfl⟩

def program : Program := [zeroBody 2,digitBody 2,LightMaskErase.body 2]

theorem zero_time_bound (W : ℕ) : zeroTime W ≤ 400*(W+1) := by
  unfold zeroTime LightMaskErase.time
  omega

theorem digit_time_bound (W : ℕ) : digitTime W ≤ 400*(W+1) := by
  unfold digitTime LightMaskErase.time
  omega

end ThreeSum.LightTernaryCodes
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


