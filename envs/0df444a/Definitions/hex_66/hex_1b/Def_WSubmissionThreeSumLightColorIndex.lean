-- Prove2me | Definitions.hex_66.hex_1b.Def_WSubmissionThreeSumLightColorIndex
-- name    : WSubmissionThreeSumLightColorIndex
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T13:31:29.512474+00:00
-- url     : https://prove2.me/theorems/661b771e-8217-5f2e-b267-3f08db3807eb
-- title:
--   W module Submission.ThreeSum.LightColorIndex
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_5a.hex_bc.Def_WSubmissionThreeSumLightMaskErase
import Definitions.hex_d3.hex_0a.Def_WSubmissionThreeSumMaskDecode
import Definitions.hex_9b.hex_c0.Def_WSubmissionThreeSumColoring
import Definitions.hex_ba.hex_ac.Def_WSubmissionThreeSumApspLangTactics
import Definitions.hex_6a.hex_7b.Def_WSubmissionThreeSumApspLangRegions
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/-!
# Actual evaluation of one member of the deterministic coloring family

Two calls to the checked mask-coordinate routine inspect the selected bits
of an original array index. Four literal color arguments determine the map
from bit patterns to the three colors. The cost is linear in the binary
width and independent of the numeric index magnitude.
-/

namespace ThreeSum.LightColorIndex

open Light LightSubsetAddress

variable {lim : Limits} {P : Program}

theorem erase_eq_iff_testBit_false {W m : ℕ} (hm : m < 2^W) (i : Fin W) :
    MaskErase.eraseMask W i.val m = m ↔ m.testBit i.val = false := by
  have h := MaskErase.eraseMask_ne_iff (MaskDecode.decode W m) i
  rw [MaskDecode.subsetMask_decode hm] at h
  simp only [MaskDecode.decode,Finset.mem_filter,Finset.mem_univ,true_and,
    Nat.mem_bitIndices] at h
  cases hb : m.testBit i.val <;> simp_all

def color {W : ℕ} (p : Coloring.Parameter W) (m : ℕ) : ℕ :=
  (p.2 (m.testBit p.1.1.val,m.testBit p.1.2.val)).val

theorem color_lt {W : ℕ} (p : Coloring.Parameter W) (m : ℕ) : color p m < 3 :=
  (p.2 _).isLt

/-- Width, index, two bit coordinates, four color-map entries, powers base. -/
def body (pErase : ℕ) : Stmt :=
  .call pErase [v 0,v 2,v 1,v 0,v 8] 9 ;;
  .call pErase [v 0,v 3,v 1,v 0,v 8] 10 ;;
  .ite (v 9 =' v 1)
    (.ite (v 10 =' v 1) (.set 0 (v 4)) (.set 0 (v 5)))
    (.ite (v 10 =' v 1) (.set 0 (v 6)) (.set 0 (v 7)))

def time (W : ℕ) : ℕ := 2*LightMaskErase.time W+150

theorem meets {pMain pErase W m powers d : ℕ}
    (hmain : P[pMain]? = some (body pErase))
    (herase : P[pErase]? = some (LightMaskErase.body pErase))
    (μ : ℕ → ℤ) (p : Coloring.Parameter W)
    (hw : (lim.space : ℤ) ≤ lim.word) (hspace : powers+(W+1) ≤ lim.space)
    (hword : ((2^(W+1) : ℕ) : ℤ) ≤ lim.word)
    (hpowers : Powers μ powers W) (hm : m < 2^W) (hd : d+W+1 ≤ lim.depth) :
    Meets lim P pMain d [W,m,p.1.1.val,p.1.2.val,
      (p.2 (false,false)).val,(p.2 (false,true)).val,
      (p.2 (true,false)).val,(p.2 (true,true)).val,powers] μ (time W)
      (fun r μ' => r = (color p m : ℤ) ∧ μ' = μ) := by
  have ha := p.1.1.isLt
  have hb := p.1.2.isLt
  have h00 := (p.2 (false,false)).isLt
  have h01 := (p.2 (false,true)).isLt
  have h10 := (p.2 (true,false)).isLt
  have h11 := (p.2 (true,true)).isLt
  have htwo : (2 : ℤ) ≤ lim.word := by
    have h2 : 2^1 ≤ 2^(W+1) := Nat.pow_le_pow_right (by decide) (by omega)
    exact (by exact_mod_cast h2 : (2 : ℤ) ≤ ((2^(W+1) : ℕ) : ℤ)).trans hword
  have hmWord : (m : ℤ) ≤ lim.word := by
    have hpow : 2^W ≤ 2^(W+1) := Nat.pow_le_pow_right (by decide) (by omega)
    exact (Int.ofNat_le.mpr (by omega : m ≤ 2^(W+1))).trans hword
  apply Meets.of_body hmain
  unfold body time
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (LightMaskErase.meets herase μ hw hspace hword hpowers W p.1.1.val m le_rfl (by omega) hm (d+1) (by omega) _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (LightMaskErase.meets herase μ hw hspace hword hpowers W p.1.1.val m le_rfl (by omega) hm (d+1) (by omega)) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightMaskErase.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [LightMaskErase.time] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, LightMaskErase.time] <;> omega)
    on_goal -1 => (rintro erasedA μ₁ ⟨hA,hmemA⟩ <;> try with_unfolding_none refine Ends.skip ?_))
  subst μ₁
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (LightMaskErase.meets herase μ hw hspace hword hpowers W p.1.2.val m le_rfl (by omega) hm (d+1) (by omega) _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (LightMaskErase.meets herase μ hw hspace hword hpowers W p.1.2.val m le_rfl (by omega) hm (d+1) (by omega)) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightMaskErase.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [LightMaskErase.time] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, LightMaskErase.time] <;> omega)
    on_goal -1 => (rintro erasedB μ₂ ⟨hB,hmemB⟩ <;> try with_unfolding_none refine Ends.skip ?_))
  subst μ₂
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.iteIffThen (erasedA = (m : ℤ)) (fun heA => ?_) (fun hnA => ?_) ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightMaskErase.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [LightMaskErase.time] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, LightMaskErase.time] <;> omega)
    all_goals (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_))
  · have hbitA := (erase_eq_iff_testBit_false hm p.1.1).mp
      (by exact_mod_cast hA.symm.trans heA)
    (focus
      (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
      refine Ends.iteIffThen (erasedB = (m : ℤ)) (fun heB => ?_) (fun hnB => ?_) ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightMaskErase.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [LightMaskErase.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => (focus
                      try have := Std.space_le (by assumption)
                      try have := Std.const_le (by assumption)
                      simp [Limits.Addr, abs_le, -abs_mul, LightMaskErase.time] <;> omega)
      all_goals (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_))
    · have hbitB := (erase_eq_iff_testBit_false hm p.1.2).mp
        (by exact_mod_cast hB.symm.trans heB)
      (focus
        (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
        refine Ends.setToThen ((p.2 (false,false)).val : ℕ) ?_ ?_ ?_
        on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightMaskErase.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [LightMaskErase.time] <;> first | omega | (ring_nf; omega)))
        on_goal -1 => (focus
                        try have := Std.space_le (by assumption)
                        try have := Std.const_le (by assumption)
                        simp [Limits.Addr, abs_le, -abs_mul, LightMaskErase.time] <;> omega)
        try with_unfolding_none refine Ends.skip ?_)
      exact ⟨by simp [color,hbitA,hbitB],rfl⟩
    · have hbitB : m.testBit p.1.2.val = true := by
        cases h : m.testBit p.1.2.val
        · have he := (erase_eq_iff_testBit_false hm p.1.2).mpr h
          exact False.elim (hnB (by simpa [he] using hB))
        · rfl
      (focus
        (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
        refine Ends.setToThen ((p.2 (false,true)).val : ℕ) ?_ ?_ ?_
        on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightMaskErase.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [LightMaskErase.time] <;> first | omega | (ring_nf; omega)))
        on_goal -1 => (focus
                        try have := Std.space_le (by assumption)
                        try have := Std.const_le (by assumption)
                        simp [Limits.Addr, abs_le, -abs_mul, LightMaskErase.time] <;> omega)
        try with_unfolding_none refine Ends.skip ?_)
      exact ⟨by simp [color,hbitA,hbitB],rfl⟩
  · have hbitA : m.testBit p.1.1.val = true := by
      cases h : m.testBit p.1.1.val
      · have he := (erase_eq_iff_testBit_false hm p.1.1).mpr h
        exact False.elim (hnA (by simpa [he] using hA))
      · rfl
    (focus
      (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
      refine Ends.iteIffThen (erasedB = (m : ℤ)) (fun heB => ?_) (fun hnB => ?_) ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightMaskErase.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [LightMaskErase.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => (focus
                      try have := Std.space_le (by assumption)
                      try have := Std.const_le (by assumption)
                      simp [Limits.Addr, abs_le, -abs_mul, LightMaskErase.time] <;> omega)
      all_goals (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_))
    · have hbitB := (erase_eq_iff_testBit_false hm p.1.2).mp
        (by exact_mod_cast hB.symm.trans heB)
      (focus
        (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
        refine Ends.setToThen ((p.2 (true,false)).val : ℕ) ?_ ?_ ?_
        on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightMaskErase.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [LightMaskErase.time] <;> first | omega | (ring_nf; omega)))
        on_goal -1 => (focus
                        try have := Std.space_le (by assumption)
                        try have := Std.const_le (by assumption)
                        simp [Limits.Addr, abs_le, -abs_mul, LightMaskErase.time] <;> omega)
        try with_unfolding_none refine Ends.skip ?_)
      exact ⟨by simp [color,hbitA,hbitB],rfl⟩
    · have hbitB : m.testBit p.1.2.val = true := by
        cases h : m.testBit p.1.2.val
        · have he := (erase_eq_iff_testBit_false hm p.1.2).mpr h
          exact False.elim (hnB (by simpa [he] using hB))
        · rfl
      (focus
        (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
        refine Ends.setToThen ((p.2 (true,true)).val : ℕ) ?_ ?_ ?_
        on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightMaskErase.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [LightMaskErase.time] <;> first | omega | (ring_nf; omega)))
        on_goal -1 => (focus
                        try have := Std.space_le (by assumption)
                        try have := Std.const_le (by assumption)
                        simp [Limits.Addr, abs_le, -abs_mul, LightMaskErase.time] <;> omega)
        try with_unfolding_none refine Ends.skip ?_)
      exact ⟨by simp [color,hbitA,hbitB],rfl⟩

def program : Program := [body 1,LightMaskErase.body 1]

theorem program_meets {W m powers d : ℕ} (μ : ℕ → ℤ) (p : Coloring.Parameter W)
    (hw : (lim.space : ℤ) ≤ lim.word) (hspace : powers+(W+1) ≤ lim.space)
    (hword : ((2^(W+1) : ℕ) : ℤ) ≤ lim.word)
    (hpowers : Powers μ powers W) (hm : m < 2^W) (hd : d+W+1 ≤ lim.depth) :
    Meets lim program 0 d [W,m,p.1.1.val,p.1.2.val,
      (p.2 (false,false)).val,(p.2 (false,true)).val,
      (p.2 (true,false)).val,(p.2 (true,true)).val,powers] μ (time W)
      (fun r μ' => r = (color p m : ℤ) ∧ μ' = μ) :=
  meets rfl rfl μ p hw hspace hword hpowers hm hd

theorem time_bound (W : ℕ) : time W ≤ 300*(W+1) := by
  unfold time LightMaskErase.time
  omega

end ThreeSum.LightColorIndex
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


