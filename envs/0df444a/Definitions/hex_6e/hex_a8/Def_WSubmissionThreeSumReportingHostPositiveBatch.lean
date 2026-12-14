-- Prove2me | Definitions.hex_6e.hex_a8.Def_WSubmissionThreeSumReportingHostPositiveBatch
-- name    : WSubmissionThreeSumReportingHostPositiveBatch
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T18:24:39.222624+00:00
-- url     : https://prove2.me/theorems/6ea89fdc-8960-53d2-b306-e101f09abcf3
-- title:
--   W module Submission.ThreeSum.ReportingHostPositiveBatch
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_87.hex_62.Def_WSubmissionThreeSumReportingHostPositive
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/-! # Exact ordered accumulation for the actual multi-parent reporting loop -/

namespace ThreeSum.ReportingHostPositiveBatch

open Finset BlockForced StoredReporting GlobalEncoding LocalCoverBounds RawIncidences RawReporting
open ReportingHostPositive

set_option linter.unusedSectionVars false

theorem flatMap_length_le {α β : Type*} (xs : List α) (f : α → List β) (G : ℕ)
    (hf : ∀ x ∈ xs, (f x).length ≤ G) : (xs.flatMap f).length ≤ xs.length*G := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      have hx := hf x (by simp)
      have ht := ih (fun y hy => hf y (by simp [hy]))
      simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.add_mul,Nat.one_mul]
      omega

variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
  [DecidableEq α] [DecidableEq β] [DecidableEq γ]

def parentAt {h : ℕ} (pres : List (List (Finset (Fin (512*h))))) (i : ℕ) := pres[i]?.getD []

theorem parentAt_eq_get {h i : ℕ} (pres : List (List (Finset (Fin (512*h))))) (hi : i < pres.length) :
    parentAt pres i = pres[i] := by simp only [parentAt,List.getElem?_eq_getElem hi,Option.getD_some]

def through {h J k : ℕ} (I : Finset (RawItem h J α β γ)) (w : Wanted h J α)
    (pres : List (List (Finset (Fin (512*h))))) (hk : k < J) (j : ℕ) :
    List (List (Finset (Fin (512*h)))) :=
  (pres.take j).flatMap (fun pre => positiveChildren I w pre hk)

theorem through_zero {h J k : ℕ} (I : Finset (RawItem h J α β γ)) (w : Wanted h J α)
    (pres : List (List (Finset (Fin (512*h))))) (hk : k < J) : through I w pres hk 0 = [] := by
  simp [through]

theorem through_succ {h J k j : ℕ} (I : Finset (RawItem h J α β γ)) (w : Wanted h J α)
    (pres : List (List (Finset (Fin (512*h))))) (hk : k < J) (hj : j < pres.length) :
    through I w pres hk (j+1) = through I w pres hk j ++ positiveChildren I w (parentAt pres j) hk := by
  rw [through,← List.take_append_getElem hj,List.flatMap_append,List.flatMap_singleton,parentAt_eq_get pres hj]
  rfl

theorem through_length_le {h J k j : ℕ} (I : Finset (RawItem h J α β γ)) (w : Wanted h J α)
    (pres : List (List (Finset (Fin (512*h))))) (hk : k < J) :
    (through I w pres hk j).length ≤ j*groupSize h := by
  exact (flatMap_length_le (pres.take j) (fun pre => positiveChildren I w pre hk) _
    (fun pre _ => positiveChildren_length_le I w pre hk)).trans
      (Nat.mul_le_mul_right _ (by simp only [List.length_take]; exact Nat.min_le_left _ _))

theorem through_all {h J k : ℕ} (I : Finset (RawItem h J α β γ)) (w : Wanted h J α)
    (pres : List (List (Finset (Fin (512*h))))) (hk : k < J) :
    through I w pres hk pres.length = pres.flatMap (fun pre => positiveChildren I w pre hk) := by
  simp only [through,List.take_length]

theorem parentAt_valid {h J k i : ℕ} (q : GlobalOutput h J)
    (pres : List (List (Finset (Fin (512*h))))) (hp : ∀ pre ∈ pres, ValidPrefix q k pre)
    (hi : i < pres.length) : ValidPrefix q k (parentAt pres i) := by
  rw [parentAt_eq_get pres hi]
  exact hp _ (List.getElem_mem hi)

end ThreeSum.ReportingHostPositiveBatch
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


