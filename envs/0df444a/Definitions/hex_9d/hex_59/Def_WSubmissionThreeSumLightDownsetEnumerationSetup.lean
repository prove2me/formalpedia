-- Prove2me | Definitions.hex_9d.hex_59.Def_WSubmissionThreeSumLightDownsetEnumerationSetup
-- name    : WSubmissionThreeSumLightDownsetEnumerationSetup
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T17:04:45.971249+00:00
-- url     : https://prove2.me/theorems/9d59bb8d-d177-5386-b804-f469bd9bede9
-- title:
--   W module Submission.ThreeSum.LightDownsetEnumerationSetup
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_80.hex_5d.Def_WSubmissionThreeSumLightDownsetEnumeration
import Definitions.hex_6a.hex_7b.Def_WSubmissionThreeSumApspLangRegions
import Definitions.hex_ba.hex_ac.Def_WSubmissionThreeSumApspLangTactics
import Definitions.hex_53.hex_1b.Def_WSubmissionThreeSumLightSubsetAddress
import Definitions.hex_d9.hex_25.Def_WSubmissionThreeSumSubsetAddress
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/-!
# A complete fixed program for compact downset enumeration

The main routine builds one power table and enumerates every layer through
the given cutoff into adjacent output cells. Its specification names the
exact compact list and bounds actual benchmark-language execution time.
-/

namespace ThreeSum.LightDownsetEnumerationSetup

open Light ThreeSum.SubsetAddress ThreeSum.LightSubsetAddress

variable {lim : Limits} {P : Program}

def body (pPowers pDownset : ℕ) : Stmt :=
  .call pPowers [v 3,v 0 +' k 1,k 2] 4 ;;
  .call pDownset [v 0,v 1,v 2,v 3] 0

def time (L cut : ℕ) : ℕ := powTableTime (L+1)+LightDownsetEnumeration.time L cut+40

theorem meets {pMain pPowers pDownset pEnum : ℕ}
    (hmain : P[pMain]? = some (body pPowers pDownset))
    (hpowers : P[pPowers]? = some powTableBody)
    (hdownset : P[pDownset]? = some (LightDownsetEnumeration.body pEnum))
    (henum : P[pEnum]? = some (LightSubsetEnumeration.body pEnum))
    {μ : ℕ → ℤ} {L cut dst work d : ℕ}
    (hw : (lim.space : ℤ) ≤ lim.word)
    (hspace : work+(L+1) ≤ lim.space)
    (hword : ((2^(L+1) : ℕ) : ℤ) ≤ lim.word)
    (hcut : cut ≤ L) (hdst : dst+downsetCap L cut ≤ work)
    (hd : d+L+2 ≤ lim.depth) :
    Meets lim P pMain d [L,cut,dst,work] μ (time L cut)
      (fun r μ' => r = (downsetCap L cut : ℤ) ∧
        SegN μ' dst (enumerateDownset L cut) ∧ Powers μ' work L ∧
        KeptBut μ μ' work dst (downsetCap L cut)) := by
  have hbase : (2 : ℤ) ≤ lim.word := by
    have hb : (2^1 : ℕ) ≤ 2^(L+1) := Nat.pow_le_pow_right (by decide) (by omega)
    have hz : (2 : ℤ) ≤ ((2^(L+1) : ℕ) : ℤ) := by exact_mod_cast hb
    exact hz.trans hword
  apply Meets.of_body hmain
  unfold body time
  have hpow := powTable_meets (d := d+1) (μ := μ) (dst := work)
    (L := L+1) (b := 2) hpowers hw hspace (by
      intro j hj
      have hb : (2^j : ℕ) ≤ 2^(L+1) := Nat.pow_le_pow_right (by decide) hj
      have hz : ((2^j : ℕ) : ℤ) ≤ ((2^(L+1) : ℕ) : ℤ) := by exact_mod_cast hb
      exact hz.trans hword)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (hpow _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (hpow) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, powTableTime,LightDownsetEnumeration.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [powTableTime,LightDownsetEnumeration.time] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, powTableTime,LightDownsetEnumeration.time] <;> omega)
    on_goal -1 => (rintro _ μ₁ ⟨hpowSeg,hsame₀⟩ <;> try with_unfolding_none refine Ends.skip ?_))
  have hpowSpec := powers_of_segment hpowSeg
  have hcall := LightDownsetEnumeration.meets (d := d+1) hdownset henum
    hw hspace hword hcut hdst hpowSpec (by omega)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (hcall _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (hcall) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, powTableTime,LightDownsetEnumeration.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [powTableTime,LightDownsetEnumeration.time] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, powTableTime,LightDownsetEnumeration.time] <;> omega)
    on_goal -1 => (rintro res μ₂ ⟨hres,hseg,hsame₁⟩ <;> try with_unfolding_none refine Ends.skip ?_))
  refine ⟨by simpa using hres,hseg,?_,?_⟩
  · intro i hi
    change μ₂ (work+i) = _
    rw [hsame₁ (work+i) (Or.inr (by omega))]
    exact hpowSpec i hi
  · intro a ha
    exact (hsame₁ a ha.2).trans (hsame₀ a (Or.inl ha.1))

def program : Program :=
  [body 1 2,powTableBody,LightDownsetEnumeration.body 3,LightSubsetEnumeration.body 3]

theorem program_meets {μ : ℕ → ℤ} {L cut dst work d : ℕ}
    (hw : (lim.space : ℤ) ≤ lim.word)
    (hspace : work+(L+1) ≤ lim.space)
    (hword : ((2^(L+1) : ℕ) : ℤ) ≤ lim.word)
    (hcut : cut ≤ L) (hdst : dst+downsetCap L cut ≤ work)
    (hd : d+L+2 ≤ lim.depth) :
    Meets lim program 0 d [L,cut,dst,work] μ (time L cut)
      (fun r μ' => r = (downsetCap L cut : ℤ) ∧
        SegN μ' dst (enumerateDownset L cut) ∧ Powers μ' work L ∧
        KeptBut μ μ' work dst (downsetCap L cut)) :=
  meets rfl rfl rfl rfl hw hspace hword hcut hdst hd

theorem time_bound {L cut : ℕ} (hcut : cut ≤ L) :
    time L cut ≤ 1200*(L+1)^2*(downsetCap L cut+1) := by
  have h := LightDownsetEnumeration.time_bound hcut
  have hL : L+1 ≤ (L+1)^2*(downsetCap L cut+1) := by
    have hs : L+1 ≤ (L+1)^2 := by
      calc
        L+1 ≤ (L+1)*(L+1) := Nat.le_mul_of_pos_left _ (by omega)
        _ = (L+1)^2 := (pow_two _).symm
    exact hs.trans (Nat.le_mul_of_pos_right _ (by omega))
  have hp : 1 ≤ (L+1)^2*(downsetCap L cut+1) := by omega
  unfold time powTableTime
  have ht : LightDownsetEnumeration.time L cut ≤
      1000*((L+1)^2*(downsetCap L cut+1)) := by simpa only [Nat.mul_assoc] using h
  calc
    _ ≤ 1200*((L+1)^2*(downsetCap L cut+1)) := by omega
    _ = _ := by ring

end ThreeSum.LightDownsetEnumerationSetup
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


