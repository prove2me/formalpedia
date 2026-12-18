-- Prove2me | solution 1 for CarbonPricingTraffic.theorem_3_4_strict
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T05:47:33.867866+00:00
-- url     : https://prove2.me/submissions/f4eaf6f1-3f9b-4601-85ab-b57bc5c7088a

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials
import Definitions.hex_c5.hex_db.Def_CarbonPricingTraffic_Smoothness
import Theorems.hex_c1.hex_64.Thm_CarbonPricingTraffic_theorem_4_2_without_potential

open CarbonPricingTraffic in
theorem solution (N : Inst) {J : Type} [Fintype J] [Nonempty J] (τ : N.Flow → N.Flow)
    (Φ : N.Flow → ℝ) (hΦ : IsConvexPotential N.feasible Φ τ) (hτ : ContinuousOn τ N.feasible)
    (g : J → N.Flow → N.Flow) (hg : ∀ j, ContinuousOn (g j) N.feasible)
    (α β : J → ℝ) (hsmooth : ∀ j, IsSmooth N (g j) (α j) (β j)) (B : J → ℝ)
    (hB : N.StrictlyFeasible g B) :
    N.StrictlyImplementable τ g (fun j => (Fintype.card J : ℝ) * (α j / (1 - β j)) * B j) := by
  obtain ⟨hB0, y, hy, hyB⟩ := hB
  have hG0 : ∀ j, 0 ≤ Inst.totalExt g j y := fun j =>
    Finset.sum_nonneg fun ip _ => mul_nonneg ((hsmooth j).2.2.2.1 y hy ip) (hy.1 ip)
  have hBpos : ∀ j, 0 < B j := fun j => lt_of_le_of_lt (hG0 j) (hyB j)
  have hlt : ∑ j, Inst.totalExt g j y / B j < (Fintype.card J : ℝ) := by
    have : ∑ j, Inst.totalExt g j y / B j < ∑ _j : J, (1 : ℝ) :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ =>
        (div_lt_one (hBpos j)).2 (hyB j)
    simpa using this
  exact (theorem_4_2_without_potential N τ Φ hΦ hτ g hg α β hsmooth B hB0 y hy hyB _ hlt).2.2.2
