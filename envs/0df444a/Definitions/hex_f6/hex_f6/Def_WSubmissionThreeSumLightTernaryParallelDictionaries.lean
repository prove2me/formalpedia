-- Prove2me | Definitions.hex_f6.hex_f6.Def_WSubmissionThreeSumLightTernaryParallelDictionaries
-- name    : WSubmissionThreeSumLightTernaryParallelDictionaries
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T07:59:50.518571+00:00
-- url     : https://prove2.me/theorems/f6f6e4e7-3f10-5066-bddc-b3e28ea32469
-- title:
--   W module Submission.ThreeSum.LightTernaryParallelDictionaries
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_10.hex_4b.Def_WSubmissionThreeSumLightFixedRadixDictionary
import Definitions.hex_2d.hex_86.Def_WSubmissionThreeSumReportingHostRelocation
import Definitions.hex_6a.hex_7b.Def_WSubmissionThreeSumApspLangRegions
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

namespace ThreeSum.LightTernaryParallelDictionaries
open Light RadixKeyLists
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
variable {lim : Limits}

def libraries (xs ys zs : List ℤ) : Program := ReportingHostRelocation.program
  (ReportingHostRelocation.program (LightFixedRadixDictionary.program xs)
    (LightFixedRadixDictionary.program ys)) (LightFixedRadixDictionary.program zs)

def body : Stmt :=
  .call 4 [v 0,v 1,v 6,v 7] 10 ;;
  .call 9 [v 2,v 3,v 6,v 8] 11 ;;
  .call 14 [v 4,v 5,v 6,v 9] 12 ;;
  .set 0 (v 12)

def program (xs ys zs : List ℤ) : Program := libraries xs ys zs++[body]

def time (xs ys zs : List ℤ) (J : ℕ) : ℕ :=
  LightFixedRadixDictionary.time xs J+LightFixedRadixDictionary.time ys J+
    LightFixedRadixDictionary.time zs J+100

def output (μ : ℕ → ℤ) (dst : ℕ) (xs : List ℤ) (p J : ℕ) : Prop :=
  μ (dst+LightRadixKeys.offset xs.length J)=((xs.length^J : ℕ) : ℤ) ∧
  Seg μ (dst+LightRadixKeys.offset xs.length J+1) (values (p : ℤ) xs J)

theorem program_meets (xs ys zs : List ℤ)
    {base0 dst0 base1 dst1 base2 dst2 p0 p1 p2 U0 U1 U2 J d : ℕ} (μ : ℕ → ℤ)
    (hw : (lim.space : ℤ) ≤ lim.word)
    (hbase0 : base0+xs.length ≤ dst0)
    (hnext0 : LightRadixKeys.space dst0 xs.length J ≤ base1)
    (hbase1 : base1+ys.length ≤ dst1)
    (hnext1 : LightRadixKeys.space dst1 ys.length J ≤ base2)
    (hbase2 : base2+zs.length ≤ dst2)
    (hspace2 : LightRadixKeys.space dst2 zs.length J ≤ lim.space)
    (hm0 : 0 < xs.length) (hm1 : 0 < ys.length) (hm2 : 0 < zs.length)
    (hb0 : ∀ x ∈ xs, |x| ≤ (U0 : ℤ))
    (hb1 : ∀ x ∈ ys, |x| ≤ (U1 : ℤ))
    (hb2 : ∀ x ∈ zs, |x| ≤ (U2 : ℤ))
    (hw0 : (LightRadixKeys.word p0 U0 J : ℤ) ≤ lim.word)
    (hw1 : (LightRadixKeys.word p1 U1 J : ℤ) ≤ lim.word)
    (hw2 : (LightRadixKeys.word p2 U2 J : ℤ) ≤ lim.word)
    (hd : d+J+4 ≤ lim.depth) :
    Meets lim (program xs ys zs) 15 d [base0,dst0,base1,dst1,base2,dst2,J,p0,p1,p2] μ
      (time xs ys zs J)
      (fun r ν => r=((dst2+LightRadixKeys.offset zs.length J : ℕ) : ℤ) ∧
        output ν dst0 xs p0 J ∧ output ν dst1 ys p1 J ∧ output ν dst2 zs p2 J ∧
        Kept μ ν base0) := by
  have hdst2 : dst2 ≤ lim.space := by unfold LightRadixKeys.space at hspace2; omega
  have hspace1 : LightRadixKeys.space dst1 ys.length J ≤ lim.space := by omega
  have hdst1 : dst1 ≤ lim.space := by unfold LightRadixKeys.space at hspace1; omega
  have hspace0 : LightRadixKeys.space dst0 xs.length J ≤ lim.space := by omega
  have h0 := ((LightFixedRadixDictionary.program_meets xs (d := d+1) μ hw hbase0 hm0 hb0 hspace0 hw0 (by omega)).append
    (LightFixedRadixDictionary.program ys |>.map (ReportingHostRelocation.relocate 5))).append
      ((LightFixedRadixDictionary.program zs |>.map (ReportingHostRelocation.relocate 10))++[body])
  have h0' : Meets lim (program xs ys zs) 4 (d+1) [base0,dst0,J,p0] μ
      (LightFixedRadixDictionary.time xs J)
      (fun r ν => r=((dst0+LightRadixKeys.offset xs.length J : ℕ) : ℤ) ∧
        output ν dst0 xs p0 J ∧ Kept μ ν base0) := by
    simpa only [program,libraries,ReportingHostRelocation.program,List.length_cons,List.length_nil,
      LightFixedRadixDictionary.program,List.length_append,List.length_map,Nat.reduceAdd,List.append_assoc,output,and_assoc] using h0
  apply Meets.of_body (by rfl : (program xs ys zs)[15]?=some body)
  unfold body time
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (h0' _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (h0') ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightFixedRadixDictionary.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [LightFixedRadixDictionary.time] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, LightFixedRadixDictionary.time] <;> omega)
    on_goal -1 => (rintro head0 μ0 ⟨hhead0,hout0,hkeep0⟩ <;> try with_unfolding_none refine Ends.skip ?_))
  have h1 := (ReportingHostRelocation.meets
    (LightFixedRadixDictionary.program_meets ys (d := d+1) μ0 hw hbase1 hm1 hb1 hspace1 hw1 (by omega))
    (LightFixedRadixDictionary.program xs)).append
      ((LightFixedRadixDictionary.program zs |>.map (ReportingHostRelocation.relocate 10))++[body])
  have h1' : Meets lim (program xs ys zs) 9 (d+1) [base1,dst1,J,p1] μ0
      (LightFixedRadixDictionary.time ys J)
      (fun r ν => r=((dst1+LightRadixKeys.offset ys.length J : ℕ) : ℤ) ∧
        output ν dst1 ys p1 J ∧ Kept μ0 ν base1) := by
    simpa only [program,libraries,ReportingHostRelocation.program,List.length_cons,List.length_nil,
      LightFixedRadixDictionary.program,List.length_append,List.length_map,Nat.reduceAdd,List.append_assoc,output,and_assoc] using h1
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (h1' _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (h1') ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightFixedRadixDictionary.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [LightFixedRadixDictionary.time] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, LightFixedRadixDictionary.time] <;> omega)
    on_goal -1 => (rintro head1 μ1 ⟨hhead1,hout1,hkeep1⟩ <;> try with_unfolding_none refine Ends.skip ?_))
  have h2 := (ReportingHostRelocation.meets
    (LightFixedRadixDictionary.program_meets zs (d := d+1) μ1 hw hbase2 hm2 hb2 hspace2 hw2 (by omega))
    (ReportingHostRelocation.program (LightFixedRadixDictionary.program xs)
      (LightFixedRadixDictionary.program ys))).append [body]
  have h2' : Meets lim (program xs ys zs) 14 (d+1) [base2,dst2,J,p2] μ1
      (LightFixedRadixDictionary.time zs J)
      (fun r ν => r=((dst2+LightRadixKeys.offset zs.length J : ℕ) : ℤ) ∧
        output ν dst2 zs p2 J ∧ Kept μ1 ν base2) := by
    simpa only [program,libraries,ReportingHostRelocation.program,List.length_cons,List.length_nil,
      LightFixedRadixDictionary.program,List.length_append,List.length_map,Nat.reduceAdd,List.append_assoc,output,and_assoc] using h2
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (h2' _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (h2') ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightFixedRadixDictionary.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [LightFixedRadixDictionary.time] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, LightFixedRadixDictionary.time] <;> omega)
    on_goal -1 => (rintro head2 ν ⟨hhead2,hout2,hkeep2⟩ <;> try with_unfolding_none refine Ends.skip ?_))
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (dst2+LightRadixKeys.offset zs.length J : ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hhead2,LightFixedRadixDictionary.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [hhead2,LightFixedRadixDictionary.time] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, hhead2,LightFixedRadixDictionary.time] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  change ((dst2+LightRadixKeys.offset zs.length J : ℕ) : ℤ)=_ ∧
    output ν dst0 xs p0 J ∧ output ν dst1 ys p1 J ∧ output ν dst2 zs p2 J ∧ Kept μ ν base0
  refine ⟨rfl,?_,?_,hout2,?_⟩
  · rcases hout0 with ⟨hheader,hseg⟩
    constructor
    · rw [hkeep2 _ (by unfold LightRadixKeys.space at hnext0 hnext1; omega),
        hkeep1 _ (by unfold LightRadixKeys.space at hnext0; omega)]
      exact hheader
    · intro a ha
      rw [hkeep2 _ (by rw [values_length] at ha; unfold LightRadixKeys.space at hnext0 hnext1; omega),
        hkeep1 _ (by rw [values_length] at ha; unfold LightRadixKeys.space at hnext0; omega)]
      exact hseg a ha
  · rcases hout1 with ⟨hheader,hseg⟩
    constructor
    · rw [hkeep2 _ (by unfold LightRadixKeys.space at hnext1; omega)]
      exact hheader
    · intro a ha
      rw [hkeep2 _ (by rw [values_length] at ha; unfold LightRadixKeys.space at hnext1; omega)]
      exact hseg a ha
  · intro a ha
    rw [hkeep2 a (by unfold LightRadixKeys.space at hnext0 hnext1; omega),
      hkeep1 a (by unfold LightRadixKeys.space at hnext0; omega),hkeep0 a ha]

def recordOutput {R : Type*} (μ : ℕ → ℤ) (dst : ℕ) (records : List R)
    (raw : R → ℤ) (p J : ℕ) : Prop :=
  μ (dst+LightRadixKeys.offset records.length J)=((records.length^J : ℕ) : ℤ) ∧
  Seg μ (dst+LightRadixKeys.offset records.length J+1)
    ((tuples records J).map (Radix.positionalHash (p : ℤ) raw))

/-- Three arrays share exactly the same literal record tuple order. Equal
keys or equal map labels retain separate physical tuple occurrences. -/
theorem program_meets_records {R : Type*} (records : List R) (raw0 raw1 raw2 : R → ℤ)
    {base0 dst0 base1 dst1 base2 dst2 p0 p1 p2 U0 U1 U2 J d : ℕ} (μ : ℕ → ℤ)
    (hw : (lim.space : ℤ) ≤ lim.word)
    (hbase0 : base0+records.length ≤ dst0)
    (hnext0 : LightRadixKeys.space dst0 records.length J ≤ base1)
    (hbase1 : base1+records.length ≤ dst1)
    (hnext1 : LightRadixKeys.space dst1 records.length J ≤ base2)
    (hbase2 : base2+records.length ≤ dst2)
    (hspace2 : LightRadixKeys.space dst2 records.length J ≤ lim.space)
    (hm : 0 < records.length)
    (hb0 : ∀ x ∈ records, |raw0 x| ≤ (U0 : ℤ))
    (hb1 : ∀ x ∈ records, |raw1 x| ≤ (U1 : ℤ))
    (hb2 : ∀ x ∈ records, |raw2 x| ≤ (U2 : ℤ))
    (hw0 : (LightRadixKeys.word p0 U0 J : ℤ) ≤ lim.word)
    (hw1 : (LightRadixKeys.word p1 U1 J : ℤ) ≤ lim.word)
    (hw2 : (LightRadixKeys.word p2 U2 J : ℤ) ≤ lim.word)
    (hd : d+J+4 ≤ lim.depth) :
    Meets lim (program (records.map raw0) (records.map raw1) (records.map raw2)) 15 d
      [base0,dst0,base1,dst1,base2,dst2,J,p0,p1,p2] μ
      (time (records.map raw0) (records.map raw1) (records.map raw2) J)
      (fun r ν => r=((dst2+LightRadixKeys.offset records.length J : ℕ) : ℤ) ∧
        recordOutput ν dst0 records raw0 p0 J ∧ recordOutput ν dst1 records raw1 p1 J ∧
        recordOutput ν dst2 records raw2 p2 J ∧ Kept μ ν base0) := by
  have hb (raw : R → ℤ) (U : ℕ) (h : ∀ x ∈ records, |raw x| ≤ (U : ℤ)) :
      ∀ x ∈ records.map raw, |x| ≤ (U : ℤ) := by
    intro x hx
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    exact h a ha
  have h := program_meets (records.map raw0) (records.map raw1) (records.map raw2) μ hw
    (by simpa using hbase0) (by simpa using hnext0) (by simpa using hbase1)
    (by simpa using hnext1) (by simpa using hbase2) (by simpa using hspace2)
    (by simpa using hm) (by simpa using hm) (by simpa using hm)
    (hb raw0 U0 hb0) (hb raw1 U1 hb1) (hb raw2 U2 hb2) hw0 hw1 hw2 hd
  simpa only [output,recordOutput,List.length_map,values_eq_map] using h

end ThreeSum.LightTernaryParallelDictionaries
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


