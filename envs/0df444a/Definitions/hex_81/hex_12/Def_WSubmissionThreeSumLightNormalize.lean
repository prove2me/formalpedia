-- Prove2me | Definitions.hex_81.hex_12.Def_WSubmissionThreeSumLightNormalize
-- name    : WSubmissionThreeSumLightNormalize
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T13:33:48.45653+00:00
-- url     : https://prove2.me/theorems/811280f7-b249-5683-8f9f-4fbdeb5a0ac5
-- title:
--   W module Submission.ThreeSum.LightNormalize
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_6e.hex_fa.Def_WSubmissionThreeSumApspLangLibMergeSort
import Mathlib.Data.List.Dedup
import Definitions.hex_ba.hex_ac.Def_WSubmissionThreeSumApspLangTactics
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/-!
# Sorting and deduplicating a single already separated color class

The merge-sort implementation and proof are reused unchanged from the
attached upstream `ThreeSumApsp/Lang/Lib/Merge{,Sort}.lean` sources. The new
linear procedure removes adjacent repeats from the sorted output. The
original membership equivalence is retained, which is the witness needed
by the three-color reduction. Duplicates are removed only inside a class.
-/

namespace ThreeSum.LightNormalize

open Light

variable {lim : Limits} {P : Program}

def emitBody (pSelf : ℕ) : Stmt :=
  .store (v 2) (M (v 0)) ;;
  .call pSelf [v 0 +' k 1,v 1 -' k 1,v 2 +' k 1] 3 ;;
  .set 0 (v 3 +' k 1)

/-- Arguments: sorted source, length, output. The last occurrence of each
value is retained, matching `List.dedup`. -/
def dedupBody (pSelf : ℕ) : Stmt :=
  .ite (k 0 <' v 1)
    (.ite (k 1 <' v 1)
      (.ite (M (v 0) =' M (v 0 +' k 1))
        (.call pSelf [v 0 +' k 1,v 1 -' k 1,v 2] 0)
        (emitBody pSelf))
      (emitBody pSelf))
    (.set 0 (k 0))

def dedupTime (n : ℕ) : ℕ := 200*n+30

theorem sorted_head_not_mem {x y : ℤ} {zs : List ℤ}
    (hs : (x::y::zs).Pairwise (· ≤ ·)) (hne : x ≠ y) : x ∉ y::zs := by
  simp only [List.pairwise_cons] at hs
  intro hx
  rcases List.mem_cons.mp hx with hxy | hx
  · exact hne hxy
  · exact hne (le_antisymm (hs.1 y (by simp)) (hs.2.1 x hx))

theorem dedup_strict {L : List ℤ} (hs : L.Pairwise (· ≤ ·)) :
    L.dedup.Pairwise (· < ·) := by
  have hle := hs.sublist (List.dedup_sublist L)
  have hne := List.nodup_dedup L
  exact (List.pairwise_and_iff.mpr ⟨hle,hne⟩).imp (fun h => lt_of_le_of_ne h.1 h.2)

theorem dedup_meets {pDedup : ℕ}
    (hprog : P[pDedup]? = some (dedupBody pDedup))
    (hw : (lim.space : ℤ) ≤ lim.word) (h1 : (1 : ℤ) ≤ lim.word) :
    ∀ (L : List ℤ) (μ : ℕ → ℤ) (src dst d : ℕ),
      L.Pairwise (· ≤ ·) → Seg μ src L → src+L.length ≤ dst →
      dst+L.length ≤ lim.space → d+L.length ≤ lim.depth →
      Meets lim P pDedup d [src,L.length,dst] μ (dedupTime L.length)
        (fun r μ' => r = (L.dedup.length : ℤ) ∧ Seg μ' dst L.dedup ∧
          SameOutside μ μ' dst L.length) := by
  intro L
  induction L with
  | nil =>
      intro μ src dst d hs hseg hsep hspace hd
      apply Meets.of_body hprog
      unfold dedupBody dedupTime
      refine Ends.iteLast (fun h => False.elim (by simp at h)) (fun _ => ?_)
      (focus
        (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
        refine Ends.setToThen (0 : ℕ) ?_ ?_ ?_
        on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
        on_goal -1 => (focus
                        try have := Std.space_le (by assumption)
                        try have := Std.const_le (by assumption)
                        simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
        try with_unfolding_none refine Ends.skip ?_)
      exact ⟨rfl,Seg.nil,SameOutside.refl⟩
  | cons x zs ih =>
      intro μ src dst d hs hseg hsep hspace hd
      have hlen : (x::zs).length = zs.length+1 := rfl
      have hzs := hs.tail
      have hsource := (seg_cons.mp hseg).1
      have htail := (seg_cons.mp hseg).2
      have hsmall := (List.dedup_sublist zs).length_le
      have hemit :
          Ends lim P d (emitBody pDedup) ⟨frame [src,zs.length+1,dst],μ⟩
            (200*zs.length+180)
            (fun σ => σ.loc 0 = ((x::zs.dedup).length : ℤ) ∧
              Seg σ.mem dst (x::zs.dedup) ∧ SameOutside μ σ.mem dst (zs.length+1)) := by
        unfold emitBody
        (focus
          (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
          refine Ends.storeToThen (dst) (x) ?_ ?_ ?_
          on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hsource,dedupTime] <;> first | omega | (ring_nf; omega)) | omega | (simp [hsource,dedupTime] <;> first | omega | (ring_nf; omega)))
          on_goal -1 => (focus
                          try have := Std.space_le (by assumption)
                          try have := Std.const_le (by assumption)
                          simp [Limits.Addr, abs_le, -abs_mul, hsource,dedupTime] <;> omega)
          try with_unfolding_none refine Ends.skip ?_)
        have htail' : Seg (Function.update μ dst x) (src+1) zs := by
          intro i hi
          rw [Function.update_of_ne (by omega)]
          exact htail i hi
        (focus
          (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
          first | refine Ends.callToThen (ih (Function.update μ dst x) (src+1) (dst+1) (d+1) hzs htail' (by omega) (by omega) (by omega) _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (ih (Function.update μ dst x) (src+1) (dst+1) (d+1) hzs htail' (by omega) (by omega) (by omega)) ?_ ?_ ?_ ?_
          on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, dedupTime] <;> first | omega | (ring_nf; omega)) | omega | (simp [dedupTime] <;> first | omega | (ring_nf; omega)))
          on_goal -1 => omega
          on_goal -1 => (focus
                          try have := Std.space_le (by assumption)
                          try have := Std.const_le (by assumption)
                          simp [Limits.Addr, abs_le, -abs_mul, dedupTime] <;> omega)
          on_goal -1 => (rintro count μ' ⟨hcount,hout,hkeep⟩ <;> try with_unfolding_none refine Ends.skip ?_))
        (focus
          (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
          refine Ends.setToThen (zs.dedup.length+1 : ℕ) ?_ ?_ ?_
          on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hcount,dedupTime] <;> first | omega | (ring_nf; omega)) | omega | (simp [hcount,dedupTime] <;> first | omega | (ring_nf; omega)))
          on_goal -1 => (focus
                          try have := Std.space_le (by assumption)
                          try have := Std.const_le (by assumption)
                          simp [Limits.Addr, abs_le, -abs_mul, hcount,dedupTime] <;> omega)
          try with_unfolding_none refine Ends.skip ?_)
        refine ⟨by simp,?_,?_⟩
        · rw [seg_cons]
          refine ⟨?_,hout⟩
          change μ' dst = x
          rw [hkeep dst (Or.inl (by omega)),Function.update_self]
        · intro a ha
          change μ' a = μ a
          rw [hkeep a (by omega),Function.update_of_ne (by omega)]
      apply Meets.of_body hprog
      unfold dedupBody dedupTime
      refine Ends.iteLast (fun _ => ?_) (fun h => False.elim (by simp at h))
      cases zs with
      | nil =>
          refine Ends.iteLast (fun h => False.elim (by simp at h)) (fun _ => ?_)
          simpa using hemit.mono (by (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))) (fun _ h => h)
      | cons y ys =>
          have hysLen : (y::ys).length = ys.length+1 := rfl
          have hnext : μ (src+1) = y := (seg_cons.mp htail).1
          refine Ends.iteLast (fun _ => ?_) (fun h => False.elim (by simp at h))
          (focus
            (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
            refine Ends.iteIffThen (x = y) (fun hxy => ?_) (fun hxy => ?_) ?_ ?_
            on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hsource,hnext,dedupTime] <;> first | omega | (ring_nf; omega)) | omega | (simp [hsource,hnext,dedupTime] <;> first | omega | (ring_nf; omega)))
            on_goal -1 => (focus
                            try have := Std.space_le (by assumption)
                            try have := Std.const_le (by assumption)
                            simp [Limits.Addr, abs_le, -abs_mul, hsource,hnext,dedupTime] <;> omega)
            all_goals (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_))
          · have hdedup : (x::y::ys).dedup = (y::ys).dedup :=
              List.dedup_cons_of_mem (by simp [hxy])
            (focus
              (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
              first | refine Ends.callToThen (ih μ (src+1) dst (d+1) hzs htail (by omega) (by omega) (by omega) _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (ih μ (src+1) dst (d+1) hzs htail (by omega) (by omega) (by omega)) ?_ ?_ ?_ ?_
              on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, dedupTime] <;> first | omega | (ring_nf; omega)) | omega | (simp [dedupTime] <;> first | omega | (ring_nf; omega)))
              on_goal -1 => omega
              on_goal -1 => (focus
                              try have := Std.space_le (by assumption)
                              try have := Std.const_le (by assumption)
                              simp [Limits.Addr, abs_le, -abs_mul, dedupTime] <;> omega)
              on_goal -1 => (rintro count μ' ⟨hcount,hout,hkeep⟩ <;> try with_unfolding_none refine Ends.skip ?_))
            refine ⟨by simpa [hdedup] using hcount,by simpa [hdedup] using hout,?_⟩
            exact hkeep.mono le_rfl (by simp)
          · have hdedup : (x::y::ys).dedup = x::(y::ys).dedup :=
              List.dedup_cons_of_notMem (sorted_head_not_mem hs hxy)
            (focus
              (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
              first | refine Ends.pieceThen (hemit) ?_ ?_ | refine Ends.pieceLast (hemit) ?_ ?_
              on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
              on_goal -1 => rintro σ h)
            with_unfolding_none refine Ends.skip ?_
            exact ⟨by simpa [hdedup] using h.1,by simpa [hdedup] using h.2.1,h.2.2⟩

/-- Arguments: class source, class length, normalized output, merge scratch. -/
def body (pSort pDedup : ℕ) : Stmt :=
  .call pSort [v 1,v 0,v 3] 4 ;;
  .call pDedup [v 0,v 1,v 2] 0

def time (n : ℕ) : ℕ := sortTime n+dedupTime n+80
def space (work n : ℕ) : ℕ := work+n

structure Procs (P : Program) (pMain : ℕ) where
  pSort : ℕ
  pHalf : ℕ
  pMerge : ℕ
  pCopy : ℕ
  pDedup : ℕ
  sort : MergeSort.Procs P pSort pHalf pMerge pCopy
  dedup : P[pDedup]? = some (dedupBody pDedup)
  main : P[pMain]? = some (body pSort pDedup)

theorem Procs.meets {pMain src dst work d : ℕ} {L : List ℤ} {μ : ℕ → ℤ}
    (C : Procs P pMain)
    (hw : (lim.space : ℤ) ≤ lim.word) (h1 : (1 : ℤ) ≤ lim.word)
    (hseg : Seg μ src L) (hsep : src+L.length ≤ dst)
    (hwork : dst+L.length ≤ work) (hspace : space work L.length ≤ lim.space)
    (hd : d+L.length+Nat.clog 2 L.length+2 ≤ lim.depth) :
    Meets lim P pMain d [src,L.length,dst,work] μ (time L.length)
      (fun r μ' => ∃ out : List ℤ,
        r = (out.length : ℤ) ∧ Seg μ' dst out ∧ out.Pairwise (· < ·) ∧
        out.length ≤ L.length ∧ (∀ z, z ∈ out ↔ z ∈ L) ∧
        ∀ a, a < work → (a < src ∨ src+L.length ≤ a) →
          (a < dst ∨ dst+L.length ≤ a) → μ' a = μ a) := by
  apply Meets.of_body C.main
  unfold body time
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (sort_meets (d := d+1) (a := src) (fr := work) C.sort hw h1 hseg (by omega) (by exact hspace) (by omega) _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (sort_meets (d := d+1) (a := src) (fr := work) C.sort hw h1 hseg (by omega) (by exact hspace) (by omega)) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, sortTime,dedupTime,space] <;> first | omega | (ring_nf; omega)) | omega | (simp [sortTime,dedupTime,space] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, sortTime,dedupTime,space] <;> omega)
    on_goal -1 => (rintro unused μ₁ ⟨⟨sorted,hsortedSeg,hperm,hsorted⟩,hkeep₁⟩ <;> try with_unfolding_none refine Ends.skip ?_))
  have hlen := hperm.length_eq
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (dedup_meets C.dedup hw h1 sorted μ₁ src dst (d+1) hsorted hsortedSeg (by omega) (by unfold space at hspace; omega) (by omega) _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (dedup_meets C.dedup hw h1 sorted μ₁ src dst (d+1) hsorted hsortedSeg (by omega) (by unfold space at hspace; omega) (by omega)) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hlen,sortTime,dedupTime] <;> first | omega | (ring_nf; omega)) | omega | (simp [hlen,sortTime,dedupTime] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, hlen,sortTime,dedupTime] <;> omega)
    on_goal -1 => (rintro count μ₂ ⟨hcount,hout,hkeep₂⟩ <;> try with_unfolding_none refine Ends.skip ?_))
  refine ⟨sorted.dedup,hcount,hout,dedup_strict hsorted,?_,?_,?_⟩
  · exact (List.dedup_sublist sorted).length_le.trans hlen.le
  · intro z
    exact List.mem_dedup.trans hperm.mem_iff
  · intro a ha hsrc hdst
    change μ₂ a = μ a
    rw [hkeep₂ a (by simpa [hlen] using hdst)]
    exact hkeep₁ a ⟨ha,hsrc⟩

def program : Program :=
  [body 1 5,sortBody 1 2 3 4,halfBody,mergeBody,copyBody,dedupBody 5]

def program_procs : Procs program 0 := ⟨1,2,3,4,5,⟨rfl,rfl,rfl,rfl⟩,rfl,rfl⟩

theorem program_meets {src dst work d : ℕ} {L : List ℤ} {μ : ℕ → ℤ}
    (hw : (lim.space : ℤ) ≤ lim.word) (h1 : (1 : ℤ) ≤ lim.word)
    (hseg : Seg μ src L) (hsep : src+L.length ≤ dst)
    (hwork : dst+L.length ≤ work) (hspace : space work L.length ≤ lim.space)
    (hd : d+L.length+Nat.clog 2 L.length+2 ≤ lim.depth) :
    Meets lim program 0 d [src,L.length,dst,work] μ (time L.length)
      (fun r μ' => ∃ out : List ℤ,
        r = (out.length : ℤ) ∧ Seg μ' dst out ∧ out.Pairwise (· < ·) ∧
        out.length ≤ L.length ∧ (∀ z, z ∈ out ↔ z ∈ L) ∧
        ∀ a, a < work → (a < src ∨ src+L.length ≤ a) →
          (a < dst ∨ dst+L.length ≤ a) → μ' a = μ a) :=
  program_procs.meets hw h1 hseg hsep hwork hspace hd

theorem time_bound (n : ℕ) : time n ≤ 400*(n+1)*(Nat.clog 2 n+1) := by
  have hsub : n-1 ≤ n := Nat.sub_le _ _
  unfold time sortTime dedupTime
  nlinarith

end ThreeSum.LightNormalize
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


