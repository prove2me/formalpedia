-- Prove2me | Definitions.hex_90.hex_41.Def_WSubmissionThreeSumLightSourceBucketOffsets
-- name    : WSubmissionThreeSumLightSourceBucketOffsets
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T08:01:54.224471+00:00
-- url     : https://prove2.me/theorems/904187a0-01b8-53e3-b3f7-5160f0a81ef3
-- title:
--   W module Submission.ThreeSum.LightSourceBucketOffsets
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_06.hex_84.Def_WSubmissionThreeSumSourceBuckets
import Definitions.hex_6a.hex_7b.Def_WSubmissionThreeSumApspLangRegions
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/-!
# Actual prefix offsets and initial scatter cursors

One linear scan of the retained count histogram writes all M+1 bucket
offsets and the M initial cursors. Original arrays before the output remain
untouched; no bucket is found by searching its original indices.
-/

namespace ThreeSum.LightSourceBucketOffsets

open Light SourceBuckets LightHistogram

set_option maxHeartbeats 1600000
set_option maxRecDepth 10000

def body : Stmt :=
  .set 6 (k 0) ;;
  .for 5 (v 3) (
    .store (v 1 +' v 5) (v 6) ;;
    .store (v 2 +' v 5) (v 6) ;;
    .set 6 (v 6 +' M (v 0 +' v 5))) ;;
  .store (v 1 +' v 3) (v 6)

def time (M : ℕ) : ℕ := 120*M+120

def Inv (μ : ℕ → ℤ) (key : ℕ → ℕ) (hist offsets cursor M N j : ℕ) (σ : State) : Prop :=
  ∃ ν : ℕ → ℤ, σ = ⟨frame [hist,offsets,cursor,M,N,j,offset key N j],ν⟩ ∧
    (∀ r < j, ν (offsets+r) = (offset key N r : ℤ) ∧
      ν (cursor+r) = (offset key N r : ℤ)) ∧
    SameOutside μ ν offsets (cursor+M-offsets)

variable {lim : Limits} {P : Program} {d : ℕ}

theorem meets {pMain : ℕ} (hmain : P[pMain]? = some body)
    {μ : ℕ → ℤ} {hist offsets cursor M N : ℕ} (key : ℕ → ℕ)
    (hw : (lim.space : ℤ) ≤ lim.word) (hN : (N : ℤ) ≤ lim.word)
    (hhist : hist+M ≤ offsets) (hoffsets : offsets+M+1 ≤ cursor)
    (hspace : cursor+M ≤ lim.space)
    (hkey : ∀ i < N, key i < M)
    (hread : ∀ r < M, μ (hist+r) = (count key r N : ℤ)) :
    Meets lim P pMain d [hist,offsets,cursor,M,N] μ (time M)
      (fun _ ν => (∀ r ≤ M, ν (offsets+r) = (offset key N r : ℤ)) ∧
        (∀ r < M, ν (cursor+r) = (offset key N r : ℤ)) ∧
        SameOutside μ ν offsets (cursor+M-offsets)) := by
  have hval : (offset key N M : ℤ) ≤ lim.word := by
    rw [offset_total hkey]
    exact hN
  apply Meets.of_body hmain
  unfold body time
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (0) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  refine Ends.pieceThen (Ends.for (Inv μ key hist offsets cursor M N) M 100
    ?start ?round ?done ?bound (Q := Inv μ key hist offsets cursor M N M)
    (T := 120*M+10) (hT := by (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega))))) ?finish
  case start =>
    refine ⟨μ,?_,?_,SameOutside.refl⟩
    · simp [update_frame_setLocal]
    · intro r hr; omega
  case round =>
    rintro i _ hi _ ⟨ν,rfl,written,kept⟩
    have hread' : ν (hist+i) = (count key i N : ℤ) :=
      (kept _ (Or.inl (by omega))).trans (hread i hi)
    have ho := offset_le hkey (show i ≤ M by omega)
    have hn := offset_le hkey (show i+1 ≤ M by omega)
    have hoWord := (Int.ofNat_le.mpr ho).trans hN
    have hnWord := (Int.ofNat_le.mpr hn).trans hN
    have hcWord := (Int.ofNat_le.mpr (count_le key i N)).trans hN
    have hsum : (offset key N i : ℤ)+(count key i N : ℤ) = (offset key N (i+1) : ℤ) := by
      rw [offset_succ,Nat.cast_add]
    (focus
      (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
      refine Ends.storeToThen (offsets+i) (offset key N i : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => (focus
                      try have := Std.space_le (by assumption)
                      try have := Std.const_le (by assumption)
                      simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    (focus
      (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
      refine Ends.storeToThen (cursor+i) (offset key N i : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => (focus
                      try have := Std.space_le (by assumption)
                      try have := Std.const_le (by assumption)
                      simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    have hread'' : Function.update (Function.update ν (offsets+i) (offset key N i : ℤ))
        (cursor+i) (offset key N i : ℤ) (hist+i) = (count key i N : ℤ) := by
      rw [Function.update_of_ne (by omega),Function.update_of_ne (by omega),hread']
    (focus
      (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
      refine Ends.setToThen (offset key N (i+1) : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hread'',hsum] <;> first | omega | (ring_nf; omega)) | omega | (simp [hread'',hsum] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => (focus
                      try have := Std.space_le (by assumption)
                      try have := Std.const_le (by assumption)
                      simp [Limits.Addr, abs_le, -abs_mul, hread'',hsum] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    refine ⟨by simp,Function.update (Function.update ν (offsets+i) (offset key N i : ℤ))
      (cursor+i) (offset key N i : ℤ),by simp [update_frame_setLocal],?_,?_⟩
    · intro r hr
      rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hr | rfl
      · constructor
        · rw [Function.update_of_ne (by omega),Function.update_of_ne (by omega)]
          exact (written r hr).1
        · rw [Function.update_of_ne (by omega),Function.update_of_ne (by omega)]
          exact (written r hr).2
      · constructor
        · rw [Function.update_of_ne (by omega),Function.update_self]
        · exact Function.update_self ..
    · intro a ha
      rw [Function.update_of_ne (by omega),Function.update_of_ne (by omega)]
      exact kept a ha
  case done =>
    intro σ _ hs
    exact hs
  case bound =>
    rintro i _ hi _ ⟨ν,rfl,_,_⟩
    simp
  case finish =>
    rintro _ ⟨ν,rfl,written,kept⟩
    (focus
      (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
      refine Ends.storeToThen (offsets+M) (offset key N M : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => (focus
                      try have := Std.space_le (by assumption)
                      try have := Std.const_le (by assumption)
                      simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    dsimp only
    refine ⟨?_,?_,?_⟩
    · intro r hr
      rcases lt_or_eq_of_le hr with hr | rfl
      · rw [Function.update_of_ne (by omega)]
        exact (written r hr).1
      · exact Function.update_self ..
    · intro r hr
      rw [Function.update_of_ne (by omega)]
      exact (written r hr).2
    · intro a ha
      rw [Function.update_of_ne (by omega)]
      exact kept a ha

def program : Program := [body]

end ThreeSum.LightSourceBucketOffsets
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


