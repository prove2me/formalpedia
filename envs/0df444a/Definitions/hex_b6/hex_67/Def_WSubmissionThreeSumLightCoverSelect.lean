-- Prove2me | Definitions.hex_b6.hex_67.Def_WSubmissionThreeSumLightCoverSelect
-- name    : WSubmissionThreeSumLightCoverSelect
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T16:10:18.21446+00:00
-- url     : https://prove2.me/theorems/b6672b54-e01c-5974-ac02-1ce67fdac1b6
-- title:
--   W module Submission.ThreeSum.LightCoverSelect
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_15.hex_7f.Def_WSubmissionThreeSumLightCoverScores
import Definitions.hex_e4.hex_0b.Def_WSubmissionThreeSumIndexedGreedy
import Definitions.hex_e5.hex_c1.Def_WSubmissionThreeSumApspLangLibCopy
import Definitions.hex_8d.hex_b2.Def_WSubmissionThreeSumApspLangLibSeg
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/-! # Actual first-maximum candidate selection from a Boolean cover matrix -/

namespace ThreeSum.LightCoverSelect

open Light

def body (pScores pMinimum : ℕ) : Stmt :=
  .call pScores [v 0,v 1,v 2,v 4,v 3] 5 ;;
  .call pMinimum [v 2,v 3] 0

def time (rows cols : ℕ) : ℕ :=
  LightCoverScores.time rows cols+LightMinimum.time rows+60

variable {lim : Limits} {P : Program} {d : ℕ}

theorem meets {pMain pScores pDot pMinimum : ℕ}
    (hmain : P[pMain]? = some (body pScores pMinimum))
    (hscores : P[pScores]? = some (LightCoverScores.body pDot))
    (hdot : P[pDot]? = some LightBooleanDot.body)
    (hminimum : P[pMinimum]? = some LightMinimum.body)
    {μ : ℕ → ℤ} {src activePtr work rows cols : ℕ}
    (matrix : ℕ → ℕ → ℕ) (active : ℕ → ℕ)
    (hw : (lim.space : ℤ) ≤ lim.word) (hd : d+1 < lim.depth)
    (hrows : 0 < rows)
    (hsrc : src+rows*cols ≤ work) (hactive : activePtr+cols ≤ work)
    (hspace : work+rows ≤ lim.space)
    (hread : ∀ i < rows, ∀ j < cols, μ (src+i*cols+j) = (matrix i j : ℤ))
    (hreadActive : ∀ j < cols, μ (activePtr+j) = (active j : ℤ))
    (hmatrix : ∀ i < rows, ∀ j < cols, matrix i j ≤ 1)
    (hactiveValue : ∀ j < cols, active j ≤ 1)
    (hword : (1 : ℤ) ≤ lim.word) :
    Meets lim P pMain d [src,activePtr,work,rows,cols] μ (time rows cols)
      (fun r μ' =>
        r = (LightMinimum.least (fun i => -(LightCoverScores.score matrix active cols i : ℤ)) rows : ℤ) ∧
        SameOutside μ μ' work rows) := by
  apply Meets.of_body hmain
  unfold body time
  have hc := LightCoverScores.meets (d := d+1) (μ := μ)
    (src := src) (activePtr := activePtr) (dst := work) (rows := rows) (cols := cols)
    hscores hdot matrix active hw hd hsrc hactive hspace hread hreadActive hmatrix hactiveValue hword
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (hc _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (hc) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightCoverScores.time,LightBooleanDot.time,LightMinimum.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [LightCoverScores.time,LightBooleanDot.time,LightMinimum.time] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, LightCoverScores.time,LightBooleanDot.time,LightMinimum.time] <;> omega)
    on_goal -1 => (rintro v μ₁ ⟨written,kept⟩ <;> try with_unfolding_none refine Ends.skip ?_))
  have hm := LightMinimum.meets (d := d+1) (μ := μ₁) (src := work) (n := rows)
    hminimum (fun i => -(LightCoverScores.score matrix active cols i : ℤ))
    hw hrows hspace written
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (hm _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (hm) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightCoverScores.time,LightBooleanDot.time,LightMinimum.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [LightCoverScores.time,LightBooleanDot.time,LightMinimum.time] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, LightCoverScores.time,LightBooleanDot.time,LightMinimum.time] <;> omega)
    on_goal -1 => (rintro r μ₂ ⟨hr,hmem⟩ <;> try with_unfolding_none refine Ends.skip ?_))
  subst μ₂
  exact ⟨hr,kept⟩

structure Procs (P : Program) (pMain : ℕ) where
  pScores : ℕ
  pDot : ℕ
  pMinimum : ℕ
  main : P[pMain]? = some (body pScores pMinimum)
  scores : P[pScores]? = some (LightCoverScores.body pDot)
  dot : P[pDot]? = some LightBooleanDot.body
  minimum : P[pMinimum]? = some LightMinimum.body

theorem Procs.meets {pMain : ℕ} (S : Procs P pMain)
    {μ : ℕ → ℤ} {src activePtr work rows cols : ℕ}
    (matrix : ℕ → ℕ → ℕ) (active : ℕ → ℕ)
    (hw : (lim.space : ℤ) ≤ lim.word) (hd : d+1 < lim.depth)
    (hrows : 0 < rows)
    (hsrc : src+rows*cols ≤ work) (hactive : activePtr+cols ≤ work)
    (hspace : work+rows ≤ lim.space)
    (hread : ∀ i < rows, ∀ j < cols, μ (src+i*cols+j) = (matrix i j : ℤ))
    (hreadActive : ∀ j < cols, μ (activePtr+j) = (active j : ℤ))
    (hmatrix : ∀ i < rows, ∀ j < cols, matrix i j ≤ 1)
    (hactiveValue : ∀ j < cols, active j ≤ 1)
    (hword : (1 : ℤ) ≤ lim.word) :
    Meets lim P pMain d [src,activePtr,work,rows,cols] μ (time rows cols)
      (fun r μ' =>
        r = (LightMinimum.least (fun i => -(LightCoverScores.score matrix active cols i : ℤ)) rows : ℤ) ∧
        SameOutside μ μ' work rows) :=
  LightCoverSelect.meets S.main S.scores S.dot S.minimum matrix active hw hd hrows
    hsrc hactive hspace hread hreadActive hmatrix hactiveValue hword

def program : Program :=
  [body 1 3,LightCoverScores.body 2,LightBooleanDot.body,LightMinimum.body]

theorem program_meets
    {μ : ℕ → ℤ} {src activePtr work rows cols : ℕ}
    (matrix : ℕ → ℕ → ℕ) (active : ℕ → ℕ)
    (hw : (lim.space : ℤ) ≤ lim.word) (hd : d+1 < lim.depth)
    (hrows : 0 < rows)
    (hsrc : src+rows*cols ≤ work) (hactive : activePtr+cols ≤ work)
    (hspace : work+rows ≤ lim.space)
    (hread : ∀ i < rows, ∀ j < cols, μ (src+i*cols+j) = (matrix i j : ℤ))
    (hreadActive : ∀ j < cols, μ (activePtr+j) = (active j : ℤ))
    (hmatrix : ∀ i < rows, ∀ j < cols, matrix i j ≤ 1)
    (hactiveValue : ∀ j < cols, active j ≤ 1)
    (hword : (1 : ℤ) ≤ lim.word) :
    Meets lim program 0 d [src,activePtr,work,rows,cols] μ (time rows cols)
      (fun r μ' =>
        r = (LightMinimum.least (fun i => -(LightCoverScores.score matrix active cols i : ℤ)) rows : ℤ) ∧
        SameOutside μ μ' work rows) :=
  meets rfl rfl rfl rfl matrix active hw hd hrows hsrc hactive hspace hread hreadActive
    hmatrix hactiveValue hword

end ThreeSum.LightCoverSelect
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


