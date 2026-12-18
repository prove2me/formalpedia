-- Prove2me | solution 1 for NudgeCongestion.capacity_truncation
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T05:05:03.731613+00:00
-- url     : https://prove2.me/submissions/b63f7066-3c35-429f-bf4d-f37d75e7d905

import Mathlib
import Definitions.hex_c1.hex_91.Def_NudgeCongestion_CNA

namespace NudgeCongestion

theorem trunc_feasible_iff {S J : Type*} [Fintype S] [Fintype J] [DecidableEq S]
    [DecidableEq J] (Z : Finset (S × J)) (C : J → ℕ) (X : Finset (S × J)) :
    IsFeasible Z (fun j => min (C j) (cbar Z j)) X ↔ IsFeasible Z C X := by
  constructor
  · rintro ⟨hXZ, h⟩
    exact ⟨hXZ, fun j hj => le_trans (h j hj) (min_le_left _ _)⟩
  · rintro ⟨hXZ, h⟩
    refine ⟨hXZ, fun j hj => le_min (h j hj) ?_⟩
    unfold load cbar
    exact Finset.card_le_card (Finset.filter_subset_filter _ hXZ)

end NudgeCongestion

open NudgeCongestion in
theorem solution {S J : Type*} [Fintype S] [Fintype J] [DecidableEq S]
    [DecidableEq J] (Z : Finset (S × J)) (C : J → ℕ) (u : ℕ → ℝ) (tb : TieBreak S J)
    (O : Finset (S × J) → J → Bool) :
    feasibleSet Z (fun j => min (C j) (cbar Z j)) = feasibleSet Z C ∧
    CNA Z (fun j => min (C j) (cbar Z j)) u tb = CNA Z C u tb ∧
    (IsSafeCap Z u tb O C → IsSafeCap Z u tb O (fun j => min (C j) (cbar Z j))) := by
  have hfe : IsFeasible Z (fun j => min (C j) (cbar Z j)) = IsFeasible Z C :=
    funext fun X => propext (trunc_feasible_iff Z C X)
  have hopt : IsCNAOpt Z (fun j => min (C j) (cbar Z j)) u = IsCNAOpt Z C u := by
    funext X; unfold IsCNAOpt; rw [hfe]
  have hset : feasibleSet Z (fun j => min (C j) (cbar Z j)) = feasibleSet Z C := by
    unfold feasibleSet; rw [hfe]
  have hcs : cnaSet Z (fun j => min (C j) (cbar Z j)) u = cnaSet Z C u := by
    ext X; unfold cnaSet; simp only [Finset.mem_filter, hset, hopt]
  have hcna : CNA Z (fun j => min (C j) (cbar Z j)) u tb = CNA Z C u tb := by
    unfold CNA; simp only [hcs]
  refine ⟨hset, hcna, fun h => ?_⟩
  unfold IsSafeCap at *; rw [hcna]; exact h
