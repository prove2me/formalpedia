-- Prove2me | Definitions.hex_9d.hex_4c.Def_WSubmissionWeightedEnumerationSetup
-- name    : WSubmissionWeightedEnumerationSetup
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T12:49:33.149988+00:00
-- url     : https://prove2.me/theorems/9d4cb455-344d-50fd-a501-9c1102905694
-- title:
--   W module Submission.Weighted.EnumerationSetup
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_70.hex_5b.Def_WSubmissionWeightedLightEnumeration
import Definitions.hex_43.hex_a7.Def_WSubmissionWeightedBankEnumeration
import Definitions.hex_ba.hex_ac.Def_WSubmissionThreeSumApspLangTactics
import Definitions.hex_6a.hex_7b.Def_WSubmissionThreeSumApspLangRegions
import Definitions.hex_53.hex_1b.Def_WSubmissionThreeSumLightSubsetAddress
import Definitions.hex_4e.hex_af.Def_WSubmissionWeightedAddresses
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
/-
Adapted from proof-factory/3sum-bound, commit
8af82141280754b0c46d3dacb926426265da6f99. Apache-2.0.
Global caller migration for weighted caches and the new rational type.
This source is a proof obligation until it has passed Lean checking.
-/

/-!
# A closed machine program for compressed ternary bank enumeration

The program constructs its own power table and then invokes the verified
three-way pruned enumeration.  Its output is exactly the sorted canonical
address bank, whose length has the ternary Gibbs bound.
-/

namespace ThreeSum.LightWeightedEnumerationSetup

open Light ThreeSum.LightSubsetAddress ThreeSum.WeightedAddresses

variable {lim : Limits} {P : Program}

def body (pPowers pEnum : ℕ) : Stmt :=
  .call pPowers [v 3,k 2 *' v 0 +' k 1,k 2] 4 ;;
  .call pEnum [v 0,v 1,k 0,v 2,v 3] 0

def time (N T : ℕ) : ℕ := powTableTime (2*N+1)+LightCacheEnumeration.time N T+40

theorem meets {pMain pPowers pEnum : ℕ}
    (hmain : P[pMain]? = some (body pPowers pEnum))
    (hpowers : P[pPowers]? = some powTableBody)
    (henum : P[pEnum]? = some (LightCacheEnumeration.body pEnum))
    {μ : ℕ → ℤ} {N T dst work d : ℕ}
    (hw : (lim.space : ℤ) ≤ lim.word)
    (hspace : work+(2*N+1) ≤ lim.space)
    (hword : ((4^(N+1) : ℕ) : ℤ) ≤ lim.word)
    (hcontrol : ((3413539902549447179746664*N+3413539902549447179746924 : ℕ) : ℤ)≤lim.word)
    (hcut : T ≤ 3413539902549447179746664*N) (hdst : dst+(codes N T).length ≤ work)
    (hd : d+N+2 ≤ lim.depth) :
    Meets lim P pMain d [N,T,dst,work] μ (time N T)
      (fun r μ' => r = ((codes N T).length : ℤ) ∧
        Seg μ' dst ((codes N T).map (fun (a : ℕ) => (a : ℤ))) ∧
        Powers μ' work (2*N) ∧ KeptBut μ μ' work dst (codes N T).length) := by
  have hbase : (2 : ℤ) ≤ lim.word := by
    have hb : (2 : ℕ) ≤ 4^(N+1) := by
      have hp : 0 < (4 : ℕ)^N := by positivity
      rw [pow_succ]
      omega
    exact (show (2 : ℤ) ≤ ((4^(N+1) : ℕ) : ℤ) by exact_mod_cast hb).trans hword
  have hpowBound : ∀ j ≤ 2*N+1, ((2^j : ℕ) : ℤ) ≤ lim.word := by
    intro j hj
    have hle : (2^j : ℕ) ≤ 4^(N+1) := by
      rw [← LightCacheEnumeration.pow_two_even]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    exact (show ((2^j : ℕ) : ℤ) ≤ ((4^(N+1) : ℕ) : ℤ) by exact_mod_cast hle).trans hword
  apply Meets.of_body hmain
  unfold body time
  have hpow := powTable_meets (d := d+1) (μ := μ) (dst := work)
    (L := 2*N+1) (b := 2) hpowers hw hspace hpowBound
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (hpow _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (hpow) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, powTableTime,LightCacheEnumeration.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [powTableTime,LightCacheEnumeration.time] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, powTableTime,LightCacheEnumeration.time] <;> omega)
    on_goal -1 => (rintro _ μ₁ ⟨hpowSeg,hsame₀⟩ <;> try with_unfolding_none refine Ends.skip ?_))
  have hpowSpec := powers_of_segment hpowSeg
  have hcall := LightCacheEnumeration.meets (W := N) henum hw hspace hword hcontrol
    N T 0 dst μ₁ le_rfl hcut (by simp) hdst hpowSpec (d+1) (by omega)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (hcall _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (hcall) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, powTableTime,LightCacheEnumeration.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [powTableTime,LightCacheEnumeration.time] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, powTableTime,LightCacheEnumeration.time] <;> omega)
    on_goal -1 => (rintro res μ₂ ⟨hres,hseg,hsame₁⟩ <;> try with_unfolding_none refine Ends.skip ?_))
  refine ⟨hres,?_,?_,?_⟩
  · simpa [LightCacheEnumeration.output, List.bind_eq_flatMap,
      ← List.map_eq_flatMap] using hseg
  · intro i hi
    change μ₂ (work+i) = _
    rw [hsame₁ (work+i) (Or.inr (by omega))]
    exact hpowSpec i hi
  · intro a ha
    exact (hsame₁ a ha.2).trans (hsame₀ a (Or.inl ha.1))

def program : Program := [body 1 2,powTableBody,LightCacheEnumeration.body 2]

theorem program_meets {μ : ℕ → ℤ} {N T dst work d : ℕ}
    (hw : (lim.space : ℤ) ≤ lim.word)
    (hspace : work+(2*N+1) ≤ lim.space)
    (hword : ((4^(N+1) : ℕ) : ℤ) ≤ lim.word)
    (hcontrol : ((3413539902549447179746664*N+3413539902549447179746924 : ℕ) : ℤ)≤lim.word)
    (hcut : T ≤ 3413539902549447179746664*N) (hdst : dst+(codes N T).length ≤ work)
    (hd : d+N+2 ≤ lim.depth) :
    Meets lim program 0 d [N,T,dst,work] μ (time N T)
      (fun r μ' => r = ((codes N T).length : ℤ) ∧
        Seg μ' dst ((codes N T).map (fun (a : ℕ) => (a : ℤ))) ∧
        Powers μ' work (2*N) ∧ KeptBut μ μ' work dst (codes N T).length) :=
  meets rfl rfl rfl hw hspace hword hcontrol hcut hdst hd

theorem time_bound (N T : ℕ) :
    time N T ≤ 500*(N+1)*((codes N T).length+1) := by
  have he := LightCacheEnumeration.time_bound N T
  have hp : 0 < (codes N T).length := by
    simpa only [codes_length] using ThreeSum.WeightedEnumeration.words_nonempty N T
  unfold time powTableTime
  nlinarith

end ThreeSum.LightWeightedEnumerationSetup
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


