-- Prove2me | Definitions.hex_64.hex_7b.Def_T69S02SharedOffset
-- name    : T69S02SharedOffset
-- status  : Definition
-- author  : @hao jia
-- created : 2026-11-30T11:19:15.034383+00:00
-- url     : https://prove2.me/theorems/647bd6f7-596a-5b7c-b068-562ee4158256
-- title:
--   A finite family of optimal intervals under a common offset
-- statement:
--   Uses a nonempty finite index type, intervals contained in a common feasible interval, the distance loss of each interval, the maximum over all objective losses, and the extreme endpoints L and R. The theorem states both simultaneous zero loss and the minimax value with an attaining feasible midpoint.
-- source:
--   S02 candidate event S02:316; source commit 9aedc3e9ecd183d23c7b6b5fc1ba18b9a4ba30b4

import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Lattice.Fold

noncomputable section

namespace SharedOffsetMinimax

abbrev Index (n : ℕ) := Fin (n + 1)

def ValidIntervals {n : ℕ} (lo hi : ℝ) (left right : Index n → ℝ) : Prop :=
  ∀ i, lo ≤ left i ∧ left i ≤ right i ∧ right i ≤ hi

def maxLeft {n : ℕ} (left : Index n → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty left

def minRight {n : ℕ} (right : Index n → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty right

def intervalLoss {n : ℕ} (left right : Index n → ℝ) (i : Index n) (b : ℝ) : ℝ :=
  max 0 (max (left i - b) (b - right i))

def maximumLoss {n : ℕ} (left right : Index n → ℝ) (b : ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i => intervalLoss left right i b)

def AllIndividuallyOptimal {n : ℕ} (left right : Index n → ℝ) (b : ℝ) : Prop :=
  ∀ i, left i ≤ b ∧ b ≤ right i

def midpoint {n : ℕ} (left right : Index n → ℝ) : ℝ :=
  (maxLeft left + minRight right) / 2

end SharedOffsetMinimax


