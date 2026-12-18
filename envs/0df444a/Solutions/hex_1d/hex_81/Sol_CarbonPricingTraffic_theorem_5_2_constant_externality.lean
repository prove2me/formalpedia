-- Prove2me | solution 1 for CarbonPricingTraffic.theorem_5_2_constant_externality
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T22:08:06.473926+00:00
-- url     : https://prove2.me/submissions/a336dd1d-2524-418a-b093-8a4cb956b089

import Mathlib
import Definitions.hex_75.hex_07.Def_CarbonPricingTraffic_PiecewiseAffine
import Theorems.hex_41.hex_91.Thm_CarbonPricingTraffic_lemma_5_2_qp_solvable

namespace CarbonPricingTraffic.C52

open PANetwork

theorem Gx_eq (N : PANetwork) (hN : N.WellFormed)
    (hconst : ∀ (i : Fin N.nI) (p q : N.SPath i), N.pathExt ⟨i, p⟩ = N.pathExt ⟨i, q⟩)
    (x : N.PFlow) (hx : x ∈ (N.toInst hN).feasible) :
    N.Gx x = ∑ i, N.pathExt ⟨i, Classical.choice (hN.2.1 i)⟩ * N.dem i := by
  obtain ⟨_, hd⟩ := hx
  simp only [PANetwork.Gx]
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hdi : ∑ p : N.SPath i, x ⟨i, p⟩ = N.dem i := hd i
  rw [← hdi, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [hconst i p (Classical.choice (hN.2.1 i))]

theorem main (N : PANetwork) (hN : N.WellFormed) (B : ℝ)
    (hconst : ∀ (i : Fin N.nI) (p q : N.SPath i), N.pathExt ⟨i, p⟩ = N.pathExt ⟨i, q⟩)
    (hfeas : ∃ x ∈ (N.toInst hN).feasible, N.Gx x ≤ B) :
    (∀ x ∈ (N.toInst hN).feasible, ∀ y ∈ (N.toInst hN).feasible, N.Gx x = N.Gx y) ∧
      IsLeast {s : ℝ | 0 ≤ s ∧ ∃ x ∈ N.WEq hN s, N.Gx x ≤ B} 0 := by
  have hG : ∀ x ∈ (N.toInst hN).feasible, ∀ y ∈ (N.toInst hN).feasible, N.Gx x = N.Gx y :=
    fun x hx y hy => by rw [Gx_eq N hN hconst x hx, Gx_eq N hN hconst y hy]
  refine ⟨hG, ⟨le_refl 0, ?_⟩, fun s hs => hs.1⟩
  obtain ⟨x0, hx0, hB⟩ := hfeas
  obtain ⟨z, _, _, hz⟩ := lemma_5_2_qp_solvable N hN 0 le_rfl
  exact ⟨z.1, hz, (hG z.1 hz.1 x0 hx0).trans_le hB⟩

end CarbonPricingTraffic.C52

open CarbonPricingTraffic in
theorem solution (N : PANetwork) (hN : N.WellFormed) (B : ℝ)
    (hconst : ∀ (i : Fin N.nI) (p q : N.SPath i), N.pathExt ⟨i, p⟩ = N.pathExt ⟨i, q⟩)
    (hfeas : ∃ x ∈ (N.toInst hN).feasible, N.Gx x ≤ B) :
    (∀ x ∈ (N.toInst hN).feasible, ∀ y ∈ (N.toInst hN).feasible, N.Gx x = N.Gx y) ∧
      IsLeast {s : ℝ | 0 ≤ s ∧ ∃ x ∈ N.WEq hN s, N.Gx x ≤ B} 0 :=
  CarbonPricingTraffic.C52.main N hN B hconst hfeas
