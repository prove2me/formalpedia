-- Prove2me | Definitions.hex_10.hex_4b.Def_WSubmissionThreeSumLightFixedRadixDictionary
-- name    : WSubmissionThreeSumLightFixedRadixDictionary
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T07:51:34.637182+00:00
-- url     : https://prove2.me/theorems/104bc9c9-ad36-5cbb-930a-05cde5dde289
-- title:
--   W module Submission.ThreeSum.LightFixedRadixDictionary
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_99.hex_2c.Def_WSubmissionThreeSumLightSignedFiniteTable
import Definitions.hex_e1.hex_51.Def_WSubmissionThreeSumLightRadixKeys
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/-! A fixed signed local dictionary followed by runtime radix product generation. -/
namespace ThreeSum.LightFixedRadixDictionary
open Light RadixKeyLists
variable {lim : Limits}
set_option maxHeartbeats 1400000

def body (pTable pKeys : ℕ) : Stmt :=
  .call pTable [v 0] 4 ;;
  .call pKeys [v 0,v 4,v 2,v 3,v 1] 5 ;;
  .set 0 (v 5)

def program (xs : List ℤ) : Program :=
  [LightSignedFiniteTable.body xs,LightRadixKeys.body 1 2,
    LightRadixRows.body 3,LightReportingAffine.body,body 0 1]

def time (xs : List ℤ) (J : ℕ) : ℕ := 7*xs.length+2+LightRadixKeys.time xs.length J+50

theorem program_meets (xs : List ℤ) {base dst p U J d : ℕ} (μ : ℕ → ℤ)
    (hw : (lim.space : ℤ) ≤ lim.word) (hbase : base+xs.length ≤ dst)
    (hm : 0 < xs.length) (hbound : ∀ x ∈ xs, |x| ≤ (U : ℤ))
    (hspace : LightRadixKeys.space dst xs.length J ≤ lim.space)
    (hword : (LightRadixKeys.word p U J : ℤ) ≤ lim.word) (hd : d+J+3 ≤ lim.depth) :
    Meets lim (program xs) 4 d [base,dst,J,p] μ (time xs J)
      (fun r ν => r=((dst+LightRadixKeys.offset xs.length J : ℕ) : ℤ) ∧
        ν (dst+LightRadixKeys.offset xs.length J)=((xs.length^J : ℕ) : ℤ) ∧
        Seg ν (dst+LightRadixKeys.offset xs.length J+1) (values (p : ℤ) xs J) ∧
        Kept μ ν base) := by
  have hdst : dst ≤ lim.space := by unfold LightRadixKeys.space at hspace; omega
  have hU : (U : ℤ) ≤ lim.word := by
    have h : U ≤ LightRadixKeys.word p U J := by unfold LightRadixKeys.word LightRadixRows.word; omega
    exact (Int.ofNat_le.mpr h).trans hword
  have hv : ∀ x ∈ xs, |x| ≤ lim.word := fun x hx => (hbound x hx).trans hU
  have ht := LightSignedFiniteTable.meets (P := program xs) (d := d+1)
    (by rfl : (program xs)[0]? = some (LightSignedFiniteTable.body xs))
    base μ hw (by omega) hv
  apply Meets.of_body (by rfl : (program xs)[4]? = some (body 0 1))
  unfold body time
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (ht _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (ht) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightRadixKeys.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [LightRadixKeys.time] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, LightRadixKeys.time] <;> omega)
    on_goal -1 => (rintro size μ₁ ⟨hsize,hlocal,hkeepTable⟩ <;> try with_unfolding_none refine Ends.skip ?_))
  have hk := LightRadixKeys.meets (P := program xs) (pMain := 1) (pRows := 2) (pAffine := 3)
    (src := base) (dst := dst) (p := p) (U := U) rfl rfl rfl
    xs hw hbase hm hbound J (d+1) μ₁ hspace hword (by omega) hlocal
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (hk _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (hk) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hsize,LightRadixKeys.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [hsize,LightRadixKeys.time] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, hsize,LightRadixKeys.time] <;> omega)
    on_goal -1 => (rintro result ν ⟨hresult,hheader,hkeys,hkeepKeys⟩ <;> try with_unfolding_none refine Ends.skip ?_))
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (dst+LightRadixKeys.offset xs.length J : ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hresult,LightRadixKeys.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [hresult,LightRadixKeys.time] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, hresult,LightRadixKeys.time] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  refine ⟨rfl,hheader,hkeys,?_⟩
  intro a ha
  exact (hkeepKeys a (by omega)).trans (hkeepTable a (Or.inl ha))

/-- The array's records remain in literal tuple order even when keys agree. -/
theorem program_meets_records {R : Type*} (records : List R) (raw : R → ℤ)
    {base dst p U J d : ℕ} (μ : ℕ → ℤ)
    (hw : (lim.space : ℤ) ≤ lim.word) (hbase : base+records.length ≤ dst)
    (hm : 0 < records.length) (hbound : ∀ x ∈ records, |raw x| ≤ (U : ℤ))
    (hspace : LightRadixKeys.space dst records.length J ≤ lim.space)
    (hword : (LightRadixKeys.word p U J : ℤ) ≤ lim.word) (hd : d+J+3 ≤ lim.depth) :
    Meets lim (program (records.map raw)) 4 d [base,dst,J,p] μ (time (records.map raw) J)
      (fun r ν => r=((dst+LightRadixKeys.offset records.length J : ℕ) : ℤ) ∧
        ν (dst+LightRadixKeys.offset records.length J)=((records.length^J : ℕ) : ℤ) ∧
        Seg ν (dst+LightRadixKeys.offset records.length J+1)
          ((tuples records J).map (Radix.positionalHash (p : ℤ) raw)) ∧ Kept μ ν base) := by
  have h := program_meets (records.map raw) μ hw (by simpa using hbase) (by simpa using hm)
    (by intro z hz; obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz; exact hbound x hx)
    (by simpa using hspace) hword hd
  simpa only [List.length_map,values_eq_map] using h
end ThreeSum.LightFixedRadixDictionary
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


