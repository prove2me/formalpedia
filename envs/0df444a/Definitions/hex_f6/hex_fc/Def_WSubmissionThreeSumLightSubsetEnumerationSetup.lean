-- Prove2me | Definitions.hex_f6.hex_fc.Def_WSubmissionThreeSumLightSubsetEnumerationSetup
-- name    : WSubmissionThreeSumLightSubsetEnumerationSetup
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T14:34:09.884568+00:00
-- url     : https://prove2.me/theorems/f6fc7dc8-ce16-50b3-a5bc-bd1c55134ee1
-- title:
--   W module Submission.ThreeSum.LightSubsetEnumerationSetup
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_96.hex_30.Def_WSubmissionThreeSumLightSubsetEnumeration
import Definitions.hex_e5.hex_c1.Def_WSubmissionThreeSumApspLangLibCopy
import Definitions.hex_8d.hex_b2.Def_WSubmissionThreeSumApspLangLibSeg
import Definitions.hex_53.hex_1b.Def_WSubmissionThreeSumLightSubsetAddress
import Definitions.hex_d9.hex_25.Def_WSubmissionThreeSumSubsetAddress
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/-!
# A fixed subset-layer enumerator with its own power-table construction

The main theorem has no supplied lookup-table correctness assumption. The
only auxiliary memory is a table of `L+1` powers of two, built once before
the recursive enumeration. The output has exactly `L.choose k` cells.
-/

namespace ThreeSum.LightSubsetEnumerationSetup

open Light ThreeSum.SubsetAddress ThreeSum.LightSubsetAddress

variable {lim : Limits} {P : Program}

def body (pPowers pEnum : ℕ) : Stmt :=
  .call pPowers [v 3,v 0 +' k 1,k 2] 4 ;;
  .call pEnum [v 0,v 1,k 0,v 2,v 3] 0

def time (L k : ℕ) : ℕ := powTableTime (L+1)+LightSubsetEnumeration.time L k+40

theorem meets {pMain pPowers pEnum : ℕ}
    (hmain : P[pMain]? = some (body pPowers pEnum))
    (hpowers : P[pPowers]? = some powTableBody)
    (henum : P[pEnum]? = some (LightSubsetEnumeration.body pEnum))
    {μ : ℕ → ℤ} {L k dst work d : ℕ}
    (hw : (lim.space : ℤ) ≤ lim.word)
    (hspace : work+(L+1) ≤ lim.space)
    (hword : ((2^(L+1) : ℕ) : ℤ) ≤ lim.word)
    (hk : k ≤ L+1) (hdst : dst+L.choose k ≤ work)
    (hd : d+L+1 ≤ lim.depth) :
    Meets lim P pMain d [L,k,dst,work] μ (time L k)
      (fun r μ' => r = (L.choose k : ℤ) ∧
        SegN μ' dst (enumerateLayer L k) ∧ Powers μ' work L ∧
        KeptBut μ μ' work dst (L.choose k)) := by
  have hpositive := LightSubsetEnumeration.work_pos L k
  have htime : 150 ≤ LightSubsetEnumeration.time L k :=
    Nat.mul_le_mul_left 150 hpositive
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
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, powTableTime,LightSubsetEnumeration.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [powTableTime,LightSubsetEnumeration.time] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, powTableTime,LightSubsetEnumeration.time] <;> omega)
    on_goal -1 => (rintro _ μ₁ ⟨hpowSeg,hsame₀⟩ <;> try with_unfolding_none refine Ends.skip ?_))
  have hpowSpec := powers_of_segment hpowSeg
  have hcall := LightSubsetEnumeration.meets henum hw hspace hword
    L k 0 dst μ₁ le_rfl hk (by simp) hdst hpowSpec (d+1) (by omega)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (hcall _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (hcall) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, powTableTime,LightSubsetEnumeration.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [powTableTime,LightSubsetEnumeration.time] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, powTableTime,LightSubsetEnumeration.time] <;> omega)
    on_goal -1 => (rintro res μ₂ ⟨hres,hseg,hsame₁⟩ <;> try with_unfolding_none refine Ends.skip ?_))
  refine ⟨by simpa using hres,?_,?_,?_⟩
  · simpa [LightSubsetEnumeration.output] using hseg
  · intro i hi
    change μ₂ (work+i) = _
    rw [hsame₁ (work+i) (Or.inr (by omega))]
    exact hpowSpec i hi
  · intro a ha
    exact (hsame₁ a ha.2).trans (hsame₀ a (Or.inl ha.1))

def program : Program := [body 1 2,powTableBody,LightSubsetEnumeration.body 2]

theorem program_meets {μ : ℕ → ℤ} {L k dst work d : ℕ}
    (hw : (lim.space : ℤ) ≤ lim.word)
    (hspace : work+(L+1) ≤ lim.space)
    (hword : ((2^(L+1) : ℕ) : ℤ) ≤ lim.word)
    (hk : k ≤ L+1) (hdst : dst+L.choose k ≤ work)
    (hd : d+L+1 ≤ lim.depth) :
    Meets lim program 0 d [L,k,dst,work] μ (time L k)
      (fun r μ' => r = (L.choose k : ℤ) ∧
        SegN μ' dst (enumerateLayer L k) ∧ Powers μ' work L ∧
        KeptBut μ μ' work dst (L.choose k)) :=
  meets rfl rfl rfl hw hspace hword hk hdst hd

theorem time_bound (L k : ℕ) : time L k ≤ 800*(L+1)*(L.choose k+1) := by
  have h := LightSubsetEnumeration.time_bound L k
  unfold time powTableTime
  nlinarith

end ThreeSum.LightSubsetEnumerationSetup
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


