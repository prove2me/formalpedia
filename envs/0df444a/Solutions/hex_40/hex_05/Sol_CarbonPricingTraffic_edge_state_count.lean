-- Prove2me | solution 1 for CarbonPricingTraffic.edge_state_count
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T20:18:42.255712+00:00
-- url     : https://prove2.me/submissions/f294b6c6-f003-47e7-a9d5-afe07465ae7a

import Mathlib
import Definitions.hex_75.hex_07.Def_CarbonPricingTraffic_PiecewiseAffine

open CarbonPricingTraffic in
theorem solution (N : PANetwork) (hN : N.WellFormed) :
    {st | ∃ s : ℝ, 0 ≤ s ∧ ∃ y ∈ N.WEq hN s, st = N.edgeState y s}.Finite ∧
      {st | ∃ s : ℝ, 0 ≤ s ∧ ∃ y ∈ N.WEq hN s, st = N.edgeState y s}.ncard ≤
        2 ^ (N.nI * N.nE) * (N.K + 1) ^ N.nE := by
  refine ⟨Set.toFinite _, ?_⟩
  calc _ ≤ (Set.univ : Set (Finset (Fin N.nI × Fin N.nE) × (Fin N.nE → Fin (N.K + 1)))).ncard :=
        Set.ncard_le_ncard (Set.subset_univ _) Set.finite_univ
    _ = 2 ^ (N.nI * N.nE) * (N.K + 1) ^ N.nE := by
        rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_finset,
          Fintype.card_fun, Fintype.card_prod]
        simp only [Fintype.card_fin]
