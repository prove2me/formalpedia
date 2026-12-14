-- Prove2me | Definitions.hex_27.hex_57.Def_WSubmissionThreeSumLightBandCandidates
-- name    : WSubmissionThreeSumLightBandCandidates
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T16:44:28.65509+00:00
-- url     : https://prove2.me/theorems/275730a1-0ad5-5622-8865-258c9fda2d63
-- title:
--   W module Submission.ThreeSum.LightBandCandidates
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_3a.hex_da.Def_WSubmissionThreeSumLightBandCandidatesTable
import Definitions.hex_6a.hex_7b.Def_WSubmissionThreeSumApspLangRegions
import Definitions.hex_ba.hex_ac.Def_WSubmissionThreeSumApspLangTactics
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/-!
# All actual flagged band-owner records

The fixed program reads the three retained rectangular lookup tables and
writes one four-cell record for each cell, in the same BC, AB, AC order.
The record position is its permanent owner-slot identity.
-/

namespace ThreeSum.LightBandCandidates

open Light BandEnumeration BandCandidateRows

set_option maxHeartbeats 2000000
set_option maxRecDepth 8000

def body (pBC pAB pAC : ℕ) : Stmt :=
  .set 5 (v 3 *' v 4) ;;
  .set 6 (v 2 *' v 3) ;;
  .set 7 (v 2 *' v 4) ;;
  .set 8 (v 5 +' v 6 +' v 7) ;;
  .call pBC [v 0,v 1,v 3,v 4] 9 ;;
  .call pAB [v 0 +' v 5,v 1 +' k 4 *' v 5,v 2,v 3] 9 ;;
  .call pAC [v 0 +' v 5 +' v 6,v 1 +' k 4 *' (v 5 +' v 6),v 2,v 4] 9 ;;
  .set 0 (v 8)

def time (a b c : ℕ) : ℕ :=
  LightBandCandidatesTable.time b c+LightBandCandidatesTable.time a b+
    LightBandCandidatesTable.time a c+250

def word (a b c : ℕ) : ℕ := a+b+c+10

def space (dst a b c : ℕ) : ℕ := dst+4*LightBandEnumeration.count a b c

structure Procs (P : Program) (pMain : ℕ) where
  pBC : ℕ
  pAB : ℕ
  pAC : ℕ
  pRowBC : ℕ
  pRowAB : ℕ
  pRowAC : ℕ
  pCellBC : ℕ
  pCellAB : ℕ
  pCellAC : ℕ
  bc : P[pBC]?=some (LightBandCandidatesTable.body pRowBC)
  ab : P[pAB]?=some (LightBandCandidatesTable.body pRowAB)
  ac : P[pAC]?=some (LightBandCandidatesTable.body pRowAC)
  rowBC : P[pRowBC]?=some (LightBandCandidatesRow.body pCellBC)
  rowAB : P[pRowAB]?=some (LightBandCandidatesRow.body pCellAB)
  rowAC : P[pRowAC]?=some (LightBandCandidatesRow.body pCellAC)
  cellBC : P[pCellBC]?=some (LightBandCandidatesCell.body .bc)
  cellAB : P[pCellAB]?=some (LightBandCandidatesCell.body .ab)
  cellAC : P[pCellAC]?=some (LightBandCandidatesCell.body .ac)
  main : P[pMain]?=some (body pBC pAB pAC)

variable {lim : Limits} {P : Program} {d : ℕ} {μ : ℕ → ℤ}
    {src dst : ℕ}

theorem Procs.meets {pMain : ℕ} (S : Procs P pMain) (A B C : Family)
    (hw : (lim.space : ℤ) ≤ lim.word) (hd : d+2 < lim.depth)
    (hsrc : src+LightBandEnumeration.count A.size B.size C.size ≤ dst)
    (hspace : space dst A.size B.size C.size ≤ lim.space)
    (hword : (word A.size B.size C.size : ℤ) ≤ lim.word)
    (htables : LightBandEnumeration.Tables μ src A B C) :
    Meets lim P pMain d [src,dst,A.size,B.size,C.size] μ (time A.size B.size C.size)
      (fun r ν => r=(LightBandEnumeration.count A.size B.size C.size : ℤ) ∧
        Seg ν dst (cells (records A B C)) ∧
        SameOutside μ ν dst (4*LightBandEnumeration.count A.size B.size C.size)) := by
  let U := A.size+B.size+C.size
  let bcN := B.size*C.size
  let abN := A.size*B.size
  let acN := A.size*C.size
  have hcount : LightBandEnumeration.count A.size B.size C.size=bcN+abN+acN := rfl
  have hsrc' : src+bcN+abN+acN ≤ dst := by simpa only [hcount,Nat.add_assoc] using hsrc
  have hspace' : dst+4*(bcN+abN+acN) ≤ lim.space := hspace
  have hAU : A.size ≤ U := by unfold U; omega
  have hBU : B.size ≤ U := by unfold U; omega
  have hCU : C.size ≤ U := by unfold U; omega
  have hwordU : ((U+10 : ℕ) : ℤ) ≤ lim.word := hword
  have hAWord : (A.size : ℤ) ≤ lim.word := (Int.ofNat_le.mpr (by omega : A.size ≤ U+10)).trans hwordU
  have hBWord : (B.size : ℤ) ≤ lim.word := (Int.ofNat_le.mpr (by omega : B.size ≤ U+10)).trans hwordU
  have hCWord : (C.size : ℤ) ≤ lim.word := (Int.ofNat_le.mpr (by omega : C.size ≤ U+10)).trans hwordU
  have hbcWord : (B.size : ℤ)*(C.size : ℤ) ≤ lim.word :=
    (by exact_mod_cast (show bcN ≤ lim.space by omega) :
      (B.size : ℤ)*(C.size : ℤ) ≤ (lim.space : ℤ)).trans hw
  have habWord : (A.size : ℤ)*(B.size : ℤ) ≤ lim.word :=
    (by exact_mod_cast (show abN ≤ lim.space by omega) :
      (A.size : ℤ)*(B.size : ℤ) ≤ (lim.space : ℤ)).trans hw
  have hacWord : (A.size : ℤ)*(C.size : ℤ) ≤ lim.word :=
    (by exact_mod_cast (show acN ≤ lim.space by omega) :
      (A.size : ℤ)*(C.size : ℤ) ≤ (lim.space : ℤ)).trans hw
  have hbcNonneg : (0 : ℤ) ≤ (B.size : ℤ)*(C.size : ℤ) := by positivity
  have habNonneg : (0 : ℤ) ≤ (A.size : ℤ)*(B.size : ℤ) := by positivity
  have hacNonneg : (0 : ℤ) ≤ (A.size : ℤ)*(C.size : ℤ) := by positivity
  have hbcBound : ∀ j < B.size, ∀ k < C.size,
      LightBandLookup.result A.lower A.upper A.size (C.lower k-B.upper j) ≤ U := by
    intro j _ k _
    exact (LightBandLookup.result_le _ _ _ _ A.sorted).trans hAU
  have habBound : ∀ i < A.size, ∀ j < B.size,
      LightBandLookup.result C.lower C.upper C.size (A.lower i+B.lower j) ≤ U := by
    intro i _ j _
    exact (LightBandLookup.result_le _ _ _ _ C.sorted).trans hCU
  have hacBound : ∀ i < A.size, ∀ k < C.size,
      LightBandLookup.result B.lower B.upper B.size (C.lower k-A.lower i) ≤ U := by
    intro i _ k _
    exact (LightBandLookup.result_le _ _ _ _ B.sorted).trans hBU
  apply Meets.of_body S.main
  unfold body time
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (bcN : ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, bcN] <;> first | omega | (ring_nf; omega)) | omega | (simp [bcN] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, bcN] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (abN : ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, abN] <;> first | omega | (ring_nf; omega)) | omega | (simp [abN] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, abN] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (acN : ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, acN] <;> first | omega | (ring_nf; omega)) | omega | (simp [acN] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, acN] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (bcN+abN+acN : ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  have hcBC := LightBandCandidatesTable.meets_segment (d := d+1) (μ := μ)
    (src := src) (dst := dst) .bc S.bc S.rowBC S.cellBC hw (by omega)
    (by change src+bcN ≤ dst; omega) (by change dst+4*bcN ≤ lim.space; omega)
    hwordU hBU hCU hbcBound htables.1
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (hcBC _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (hcBC) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightBandCandidatesTable.time,LightBandCandidatesRow.time, LightBandCandidatesCell.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [LightBandCandidatesTable.time,LightBandCandidatesRow.time, LightBandCandidatesCell.time] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, LightBandCandidatesTable.time,LightBandCandidatesRow.time, LightBandCandidatesCell.time] <;> omega)
    on_goal -1 => (rintro unused ν₁ ⟨hbc,hkeepBC⟩ <;> try with_unfolding_none refine Ends.skip ?_))
  have habRead : ∀ i < A.size, ∀ j < B.size,
      ν₁ (src+bcN+i*B.size+j)=
        (LightBandLookup.result C.lower C.upper C.size (A.lower i+B.lower j) : ℤ) := by
    intro i hi j hj
    have hh := index_lt hi hj
    rw [hkeepBC _ (Or.inl (by change i*B.size+j < abN at hh; omega))]
    exact htables.2.1 i hi j hj
  have hcAB := LightBandCandidatesTable.meets_segment (d := d+1) (μ := ν₁)
    (src := src+bcN) (dst := dst+4*bcN) .ab S.ab S.rowAB S.cellAB hw (by omega)
    (by change src+bcN+abN ≤ dst+4*bcN; omega)
    (by change dst+4*bcN+4*abN ≤ lim.space; omega)
    hwordU hAU hBU habBound habRead
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (hcAB _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (hcAB) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightBandCandidatesTable.time,LightBandCandidatesRow.time, LightBandCandidatesCell.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [LightBandCandidatesTable.time,LightBandCandidatesRow.time, LightBandCandidatesCell.time] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, LightBandCandidatesTable.time,LightBandCandidatesRow.time, LightBandCandidatesCell.time] <;> omega)
    on_goal -1 => (rintro unused ν₂ ⟨hab,hkeepAB⟩ <;> try with_unfolding_none refine Ends.skip ?_))
  have hacRead : ∀ i < A.size, ∀ k < C.size,
      ν₂ (src+bcN+abN+i*C.size+k)=
        (LightBandLookup.result B.lower B.upper B.size (C.lower k-A.lower i) : ℤ) := by
    intro i hi k hk
    have hh := index_lt hi hk
    rw [hkeepAB _ (Or.inl (by change i*C.size+k < acN at hh; omega)),
      hkeepBC _ (Or.inl (by change i*C.size+k < acN at hh; omega))]
    exact htables.2.2 i hi k hk
  have hcAC := LightBandCandidatesTable.meets_segment (d := d+1) (μ := ν₂)
    (src := src+bcN+abN) (dst := dst+4*(bcN+abN)) .ac S.ac S.rowAC S.cellAC hw (by omega)
    (by change src+bcN+abN+acN ≤ dst+4*(bcN+abN); omega)
    (by change dst+4*(bcN+abN)+4*acN ≤ lim.space; omega)
    hwordU hAU hCU hacBound hacRead
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (hcAC _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (hcAC) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightBandCandidatesTable.time,LightBandCandidatesRow.time, LightBandCandidatesCell.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [LightBandCandidatesTable.time,LightBandCandidatesRow.time, LightBandCandidatesCell.time] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, LightBandCandidatesTable.time,LightBandCandidatesRow.time, LightBandCandidatesCell.time] <;> omega)
    on_goal -1 => (rintro unused ν₃ ⟨hac,hkeepAC⟩ <;> try with_unfolding_none refine Ends.skip ?_))
  have hbc' : Seg ν₃ dst (cells (rect B.size C.size (BandCandidateRows.bc A B C))) := by
    apply (hbc.of_sameOutside hkeepAB (Or.inl (by rw [cells_length,rect_length]))).of_sameOutside
      hkeepAC (Or.inl (by rw [cells_length,rect_length]; change dst+4*bcN ≤ dst+4*(bcN+abN); omega))
  have hab' : Seg ν₃ (dst+4*bcN) (cells (rect A.size B.size (BandCandidateRows.ab A B C))) :=
    hab.of_sameOutside hkeepAC (Or.inl (by
      rw [cells_length,rect_length]
      change dst+4*bcN+4*abN ≤ dst+4*(bcN+abN)
      omega))
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (LightBandEnumeration.count A.size B.size C.size : ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hcount] <;> first | omega | (ring_nf; omega)) | omega | (simp [hcount] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, hcount] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  refine ⟨rfl,?_,?_⟩
  · rw [records,cells,List.flatMap_append,List.flatMap_append]
    change Seg ν₃ dst (cells (rect B.size C.size (BandCandidateRows.bc A B C)) ++
      (cells (rect A.size B.size (BandCandidateRows.ab A B C)) ++ cells (rect A.size C.size (BandCandidateRows.ac A B C))))
    apply seg_append.mpr
    refine ⟨hbc',?_⟩
    rw [cells_length,rect_length]
    apply seg_append.mpr
    refine ⟨hab',?_⟩
    rw [cells_length,rect_length]
    change Seg ν₃ (dst+4*bcN+4*abN)
      (cells (rect A.size C.size (fun i k => make .ac i k
        (LightBandLookup.result B.lower B.upper B.size (C.lower k-A.lower i)))))
    rw [show dst+4*bcN+4*abN=dst+4*(bcN+abN) by ring]
    exact hac
  · intro a ha
    change ν₃ a=μ a
    unfold Outside at ha
    rw [hkeepAC a (by unfold Outside; rw [hcount] at ha; omega),
      hkeepAB a (by unfold Outside; rw [hcount] at ha; omega),
      hkeepBC a (by unfold Outside; rw [hcount] at ha; omega)]

def program : Program :=
  [body 1 2 3,LightBandCandidatesTable.body 4,LightBandCandidatesTable.body 5,
    LightBandCandidatesTable.body 6,LightBandCandidatesRow.body 7,
    LightBandCandidatesRow.body 8,LightBandCandidatesRow.body 9,
    LightBandCandidatesCell.body .bc,LightBandCandidatesCell.body .ab,LightBandCandidatesCell.body .ac]

def programProcs : Procs program 0 :=
  ⟨1,2,3,4,5,6,7,8,9,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem program_meets (A B C : Family)
    (hw : (lim.space : ℤ) ≤ lim.word) (hd : d+2 < lim.depth)
    (hsrc : src+LightBandEnumeration.count A.size B.size C.size ≤ dst)
    (hspace : space dst A.size B.size C.size ≤ lim.space)
    (hword : (word A.size B.size C.size : ℤ) ≤ lim.word)
    (htables : LightBandEnumeration.Tables μ src A B C) :
    Meets lim program 0 d [src,dst,A.size,B.size,C.size] μ (time A.size B.size C.size)
      (fun r ν => r=(LightBandEnumeration.count A.size B.size C.size : ℤ) ∧
        Seg ν dst (cells (records A B C)) ∧
        SameOutside μ ν dst (4*LightBandEnumeration.count A.size B.size C.size)) :=
  programProcs.meets A B C hw hd hsrc hspace hword htables

theorem time_bound (a b c : ℕ) :
    time a b c ≤ 1000*(LightBandEnumeration.count a b c+a+b+c+1) := by
  unfold time LightBandCandidatesTable.time LightBandCandidatesRow.time
    LightBandCandidatesCell.time LightBandEnumeration.count
  nlinarith

end ThreeSum.LightBandCandidates
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


