-- Prove2me | Definitions.hex_71.hex_49.Def_WSubmissionThreeSumLightTernaryFinalPreparation
-- name    : WSubmissionThreeSumLightTernaryFinalPreparation
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T15:32:54.691787+00:00
-- url     : https://prove2.me/theorems/7149a0d4-e340-57c6-9e15-a06526bc9451
-- title:
--   W module Submission.ThreeSum.LightTernaryFinalPreparation
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_b2.hex_11.Def_WSubmissionThreeSumLightOriginalCollisionScore
import Definitions.hex_53.hex_1b.Def_WSubmissionThreeSumLightSubsetAddress
import Definitions.hex_e5.hex_c1.Def_WSubmissionThreeSumApspLangLibCopy
import Definitions.hex_8d.hex_b2.Def_WSubmissionThreeSumApspLangLibSeg
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/-! Actual final cleanup prerequisites: one power table and both literal
original-source collision histograms, with exact untouched-memory semantics. -/
noncomputable section
namespace ThreeSum.LightTernaryFinalPreparation
open Light LightSubsetAddress
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000

def body : Stmt :=
  .call 4 [v 5,v 6 +' k 1,k 2] 9 ;;
  .call 0 [v 0,v 1,v 7,v 4] 9 ;;
  .call 0 [v 2,v 3,v 8,v 4] 0

def program : Program := LightOriginalCollisionScore.program ++ [powTableBody,body]
def time (nB nC q W : ℕ) : ℕ :=
  powTableTime (W+1)+LightOriginalCollisionScore.time nB q+LightOriginalCollisionScore.time nC q+200

def Unwritten (powers W histB histC q x : ℕ) : Prop :=
  (x < powers ∨ powers+(W+1) ≤ x) ∧ (x < histB ∨ histB+q ≤ x) ∧ (x < histC ∨ histC+q ≤ x)

variable {lim : Limits}

theorem meets {keyB nB keyC nC q powers W histB histC d : ℕ}
    (μ : ℕ → ℤ) (keysB keysC : ℕ → ℕ)
    (hw : (lim.space : ℤ) ≤ lim.word)
    (hkeyB : keyB+nB ≤ powers) (hkeyC : keyC+nC ≤ powers)
    (hpowers : powers+(W+1) ≤ histB) (hhistB : histB+q ≤ histC) (hhistC : histC+q ≤ lim.space)
    (hwordB : ((nB*nB+nB+q+16 : ℕ) : ℤ) ≤ lim.word)
    (hwordC : ((nC*nC+nC+q+16 : ℕ) : ℤ) ≤ lim.word)
    (hpowerWord : ((2^(W+1) : ℕ) : ℤ) ≤ lim.word)
    (hkeysB : ∀ i < nB, keysB i < q) (hkeysC : ∀ i < nC, keysC i < q)
    (hreadB : ∀ i < nB, μ (keyB+i) = (keysB i : ℤ))
    (hreadC : ∀ i < nC, μ (keyC+i) = (keysC i : ℤ))
    (hd : d+3 ≤ lim.depth) :
    Meets lim program 5 d [keyB,nB,keyC,nC,q,powers,W,histB,histC] μ (time nB nC q W)
      (fun _ ν => Powers ν powers W ∧
        (∀ k < q, ν (histB+k) = (LightHistogram.count keysB k nB : ℤ)) ∧
        (∀ k < q, ν (histC+k) = (LightHistogram.count keysC k nC : ℤ)) ∧
        Kept μ ν powers ∧ (∀ x, Unwritten powers W histB histC q x → ν x = μ x)) := by
  have hp := powTable_meets (P := program) (p := 4) (d := d+1) (μ := μ)
    (dst := powers) (L := W+1) (b := 2) rfl hw (by omega) (by
      intro j hj
      exact (Int.ofNat_le.mpr (Nat.pow_le_pow_right (by decide) hj)).trans hpowerWord)
  apply Meets.of_body (p := 5) (by rfl : program[5]? = some body)
  unfold body time
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (hp _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (hp) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, powTableTime,LightOriginalCollisionScore.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [powTableTime,LightOriginalCollisionScore.time] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, powTableTime,LightOriginalCollisionScore.time] <;> omega)
    on_goal -1 => (rintro ignored ν ⟨hPowers,hRestP⟩ <;> try with_unfolding_none refine Ends.skip ?_))
  have hPB := powers_of_segment hPowers
  have hreadB' : ∀ i < nB, ν (keyB+i) = (keysB i : ℤ) := by
    intro i hi
    exact (hRestP _ (Or.inl (by omega))).trans (hreadB i hi)
  have hB := LightOriginalCollisionScore.meets (P := program) (pMain := 0) (pHist := 1)
    (pFill := 2) (pSum := 3) (d := d+1) (src := keyB) (n := nB) (hist := histB) (q := q) rfl rfl rfl rfl ν keysB hw (by omega) (by omega)
    (Or.inl (by omega)) hwordB hkeysB hreadB' (by omega)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (hB _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (hB) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, powTableTime,LightOriginalCollisionScore.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [powTableTime,LightOriginalCollisionScore.time] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, powTableTime,LightOriginalCollisionScore.time] <;> omega)
    on_goal -1 => (rintro ignoredB ξ ⟨hScoreB,hCountsB,hRestB⟩ <;> try with_unfolding_none refine Ends.skip ?_))
  have hreadC' : ∀ i < nC, ξ (keyC+i) = (keysC i : ℤ) := by
    intro i hi
    exact (hRestB _ (Or.inl (by omega))).trans ((hRestP _ (Or.inl (by omega))).trans (hreadC i hi))
  have hC := LightOriginalCollisionScore.meets (P := program) (pMain := 0) (pHist := 1)
    (pFill := 2) (pSum := 3) (d := d+1) (src := keyC) (n := nC) (hist := histC) (q := q) rfl rfl rfl rfl ξ keysC hw (by omega) (by omega)
    (Or.inl (by omega)) hwordC hkeysC hreadC' (by omega)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (hC _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (hC) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, powTableTime,LightOriginalCollisionScore.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [powTableTime,LightOriginalCollisionScore.time] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, powTableTime,LightOriginalCollisionScore.time] <;> omega)
    on_goal -1 => (rintro ignoredC ζ ⟨hScoreC,hCountsC,hRestC⟩ <;> try with_unfolding_none refine Ends.skip ?_))
  refine ⟨?_,?_,hCountsC,?_,?_⟩
  · intro i hi
    change ζ (powers+i) = (2^i : ℕ)
    rw [hRestC _ (Or.inl (by omega)),hRestB _ (Or.inl (by omega))]
    exact hPB i hi
  · intro k hk
    exact (hRestC _ (Or.inl (by omega))).trans (hCountsB k hk)
  · intro x hx
    exact (hRestC _ (Or.inl (by omega))).trans
      ((hRestB _ (Or.inl (by omega))).trans (hRestP _ (Or.inl hx)))
  · intro x hx
    exact (hRestC x hx.2.2).trans ((hRestB x hx.2.1).trans (hRestP x hx.1))

@[simp] theorem program_length : program.length = 6 := rfl

theorem time_eq (nB nC q W : ℕ) : time nB nC q W = 74*(nB+nC)+26*q+17*W+659 := by
  unfold time
  rw [LightOriginalCollisionScore.time_eq,LightOriginalCollisionScore.time_eq]
  unfold powTableTime
  ring

end ThreeSum.LightTernaryFinalPreparation
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


