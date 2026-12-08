-- Prove2me | Definitions.hex_72.hex_be.Def_Prove2MeLSolitaireLimitShapes
-- name    : Prove2MeLSolitaireLimitShapes
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-08T06:15:25.913579+00:00
-- url     : https://prove2.me/theorems/72be208b-b645-5e9a-aa54-a43de0eebce4
-- title:
--   L-solitaire fixed-scale counterexample and diverging-scale limit theorem — definitions
-- statement:
--   A state is a decreasing list of positive piles. A turn removes the number of chosen layers within each pile, gathers all removed cards as one new pile, discards zeros, and sorts. A recurrent state returns after a positive number of turns. The stable reference has the largest fixed-point mass at most n. The profile scales horizontally by the index floor(ax) and vertically by a divided by its own mass.
-- source:
--   Eriksson–Jonsson–Sjöstrand, Conjecture 1 and Definitions 2–4, https://combinatorialpress.com/article/ojac/vol15/192.pdf

import Mathlib

namespace Prove2MeLSolitaireLimitShapes

def Partition (a : List ℕ) : Prop := a.Pairwise (· ≥ ·) ∧ ∀ j ∈ a, 0 < j

noncomputable def removed (L : Set ℕ) (j : ℕ) : ℕ := Set.ncard (L ∩ Set.Icc 1 j)

noncomputable def move (L : Set ℕ) (a : List ℕ) : List ℕ :=
  let new := (a.map (removed L)).sum
  (new::a.map (fun j => j-removed L j)).filter (0 < ·) |>.mergeSort (· ≥ ·)

def Recurrent (L : Set ℕ) (n : ℕ) (a : List ℕ) : Prop :=
  Partition a ∧ a.sum=n ∧ ∃ t : ℕ, 0 < t ∧ ((move L)^[t]) a=a

def StableReference (L : Set ℕ) (n : ℕ) (a : List ℕ) : Prop :=
  Partition a ∧ a.sum ≤ n ∧ move L a=a ∧
  ∀ b : List ℕ, Partition b → b.sum ≤ n → move L b=b → b.sum ≤ a.sum

noncomputable def profile (scale : ℝ) (a : List ℕ) (x : ℝ) : ℝ :=
  scale/(a.sum : ℝ)*(a[⌊scale*x⌋₊]?.getD 0 : ℝ)

def layers (n : ℕ) : Set ℕ := Set.Icc 1 (n/2+1)

def reference (n : ℕ) : List ℕ :=
  let B := n/2+1
  let h := (n+B)/2
  [h,h-B].filter (0 < ·)

end Prove2MeLSolitaireLimitShapes


