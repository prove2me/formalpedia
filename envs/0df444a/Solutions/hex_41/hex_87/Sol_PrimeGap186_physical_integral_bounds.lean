-- Prove2me | solution 1 for PrimeGap186.physical_integral_bounds
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T11:19:23.370745+00:00
-- url     : https://prove2.me/submissions/de14308c-014e-401f-bb9c-9186563cd9cf
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_96.hex_42.Def_PrimeGaps186Defs
import Theorems.hex_89.hex_3f.Thm_PrimeGap186_trial_cap_grid
import Theorems.hex_19.hex_6d.Thm_PrimeGap186_trialIH_three_table_enclosure
import Theorems.hex_88.hex_f1.Thm_PrimeGap186_trialJLambdaH_signed_lower_enclosure
import Theorems.hex_04.hex_4c.Thm_PrimeGap186_trial_cap_inactive_below
import Theorems.hex_36.hex_b3.Thm_PrimeGap186_physical_outer_component_bounds
import Theorems.hex_bf.hex_95.Thm_PrimeGap186_physical_inner_component_bounds
import Theorems.hex_99.hex_ed.Thm_PrimeGap186_trial_energy_table_certificate
import Theorems.hex_ba.hex_f6.Thm_PrimeGap186_trial_signed_table_certificate
open PrimeGap186 MeasureTheory
set_option maxHeartbeats 1600000 in
theorem solution :
  (∀ j : Fin PrimeGap186.outerOrderTwoBounds.length,
    PrimeGap186.physicalSourceOuterRoot 0 j.val /
        ((23685317816 : ℝ) / (10 : ℝ) ^ 24) ≤
      ((PrimeGap186.outerOrderTwoBounds.get j).2.1 : ℝ) / (10 : ℝ) ^ 18 ∧
    PrimeGap186.physicalSourceOuterFace 0 j.val /
        ((23685317816 : ℝ) / (10 : ℝ) ^ 24) ≤
      ((PrimeGap186.outerOrderTwoBounds.get j).2.2.1 : ℝ) / (10 : ℝ) ^ 18) ∧
  (∀ j : Fin PrimeGap186.outerOrderFiveHalvesBounds.length,
    PrimeGap186.physicalSourceOuterRoot 1 j.val /
        ((23685317816 : ℝ) / (10 : ℝ) ^ 24) ≤
      ((PrimeGap186.outerOrderFiveHalvesBounds.get j).2.1 : ℝ) / (10 : ℝ) ^ 18 ∧
    PrimeGap186.physicalSourceOuterFace 1 j.val /
        ((23685317816 : ℝ) / (10 : ℝ) ^ 24) ≤
      ((PrimeGap186.outerOrderFiveHalvesBounds.get j).2.2.1 : ℝ) / (10 : ℝ) ^ 18) ∧
  (∀ j : Fin PrimeGap186.innerBaseOrderTwoBounds.length,
    PrimeGap186.physicalSourceInnerMass 2 j.val /
        ((23685317816 : ℝ) / (10 : ℝ) ^ 24) ≤
      ((PrimeGap186.innerBaseOrderTwoBounds.get j).1 : ℝ) / (10 : ℝ) ^ 18) ∧
  (∀ j : Fin PrimeGap186.innerBaseOrderFiveHalvesBounds.length,
    PrimeGap186.physicalSourceInnerMass 3 j.val /
        ((23685317816 : ℝ) / (10 : ℝ) ^ 24) ≤
      ((PrimeGap186.innerBaseOrderFiveHalvesBounds.get j).1 : ℝ) / (10 : ℝ) ^ 18) ∧
  (∀ j : Fin PrimeGap186.innerEnlargedOrderTwoBounds.length,
    PrimeGap186.physicalSourceInnerMass 4 j.val /
        ((23685317816 : ℝ) / (10 : ℝ) ^ 24) ≤
      ((PrimeGap186.innerEnlargedOrderTwoBounds.get j).1 : ℝ) / (10 : ℝ) ^ 18) ∧
  (∀ j : Fin PrimeGap186.innerEnlargedOrderFiveHalvesBounds.length,
    PrimeGap186.physicalSourceInnerMass 5 j.val /
        ((23685317816 : ℝ) / (10 : ℝ) ^ 24) ≤
      ((PrimeGap186.innerEnlargedOrderFiveHalvesBounds.get j).1 : ℝ) / (10 : ℝ) ^ 18) ∧
  (23685317816 : ℝ) / (10 : ℝ) ^ 24 ≤ PrimeGap186.trialIH ∧
  PrimeGap186.trialIH ≤ (23685317890 : ℝ) / (10 : ℝ) ^ 24 ∧
  (90248755123 : ℝ) / (10 : ℝ) ^ 24 ≤ PrimeGap186.trialJLambdaH := by
  obtain ⟨o₁,o₂⟩ := physical_outer_component_bounds
  obtain ⟨a,b,c,d⟩ := physical_inner_component_bounds
  refine ⟨o₁,o₂,a,b,c,d,?_⟩
  have hp : 0 < trialPhysicalNormalizer := trial_cap_grid.1
  obtain ⟨L,U,hw,hlo,hhi⟩ := trial_energy_table_certificate
  have h := trialIH_three_table_enclosure.2 L U (by
    intro k hk t
    have e := hw k hk t
    dsimp only at e ⊢
    by_cases ht : t.val < k
    · rw [if_pos ht] at e
      rw [trial_cap_inactive_below t.val k ht]
      exact e
    · rw [if_neg ht] at e
      exact e)
  refine ⟨le_trans ((le_div_iff₀ hp).mpr hlo) h.1,
    le_trans h.2 ((div_le_iff₀ hp).mpr hhi), ?_⟩
  obtain ⟨l,u,hm,hj⟩ := trial_signed_table_certificate
  exact le_trans hj (trialJLambdaH_signed_lower_enclosure l u hm)
