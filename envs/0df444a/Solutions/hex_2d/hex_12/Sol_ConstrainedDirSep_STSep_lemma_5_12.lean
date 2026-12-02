-- Prove2me | solution 1 for ConstrainedDirSep.STSep.lemma_5_12
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:02:52.57082+00:00
-- url     : https://prove2.me/submissions/94265471-fa57-4d2f-9e20-e14b8ba7da05

import Definitions.hex_75.hex_7b.Def_ConstrainedDirSep_STSep_Quadrant
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.Max
import Mathlib.Data.Int.Cast.Basic
import Mathlib.Tactic
set_option autoImplicit false

open ConstrainedDirSep.STSep

private theorem chain_of_no_inversions (T : Set (ℕ × ℕ))
    (h : ∀ x ∈ T, ∀ y ∈ T, x.1 < y.1 → y.2 < x.2 → False) :
    IsIncreasingChain T := by
  intro x hx y hy
  by_contra hcmp
  have hcases : (x.1 < y.1 ∧ y.2 < x.2) ∨ (y.1 < x.1 ∧ x.2 < y.2) := by omega
  rcases hcases with hxy | hyx
  · exact h x hx y hy hxy.1 hxy.2
  · exact h y hy x hx hyx.1 hyx.2

theorem solution (Q : Finset Quadrant) (di dj : ℕ)
    (hQ : ∀ c ∈ Q, c.WellRanged di dj)
    (F B : Set (ℕ × ℕ))
    (hF : ∀ pq ∈ F, 1 ≤ pq.1 ∧ pq.1 ≤ di ∧ 1 ≤ pq.2 ∧ pq.2 ≤ dj)
    (hB : ∀ pq ∈ B, 1 ≤ pq.1 ∧ pq.1 ≤ di ∧ 1 ≤ pq.2 ∧ pq.2 ≤ dj)
    (h1 : ∀ pq ∈ F, (Quadrant.se (pq.1 + 1) (pq.2 - 1)).Nonvacuous di dj →
      Quadrant.se (pq.1 + 1) (pq.2 - 1) ∈ Q)
    (h2 : ∀ pq ∈ B, (Quadrant.nw (pq.1 - 1) (pq.2 + 1)).Nonvacuous di dj →
      Quadrant.nw (pq.1 - 1) (pq.2 + 1) ∈ Q) :
    IsIncreasingChain (F ∩ window Q di dj) ∧
      IsIncreasingChain (B ∩ window Q di dj) := by
  constructor
  · apply chain_of_no_inversions
    intro x hx y hy hxy hyx
    have hxrange := hF x hx.1
    have hyrange := hF y hy.1
    have hnv : (Quadrant.se (x.1 + 1) (x.2 - 1)).Nonvacuous di dj := by
      dsimp [Quadrant.Nonvacuous]
      constructor <;> omega
    have hhold := hy.2.2.2.2.2 (Quadrant.se (x.1 + 1) (x.2 - 1)) (h1 x hx.1 hnv)
    exact hhold ⟨by omega, by omega⟩
  · apply chain_of_no_inversions
    intro x hx y hy hxy hyx
    have hxrange := hB x hx.1
    have hyrange := hB y hy.1
    have hnv : (Quadrant.nw (y.1 - 1) (y.2 + 1)).Nonvacuous di dj := by
      dsimp [Quadrant.Nonvacuous]
      constructor <;> omega
    have hhold := hx.2.2.2.2.2 (Quadrant.nw (y.1 - 1) (y.2 + 1)) (h2 y hy.1 hnv)
    exact hhold ⟨by omega, by omega⟩
