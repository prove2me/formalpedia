-- Prove2me | solution 1 for MetricTesting.Characterization.testing_removal_equivalence
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T15:00:08.666054+00:00
-- url     : https://prove2.me/submissions/a5e28470-9125-4ffe-8544-d3c245a4e75a

import Theorems.hex_7f.hex_46.Thm_MetricTesting_Characterization_removal_forward_tester
import Theorems.hex_a6.hex_b9.Thm_MetricTesting_Characterization_tester_removal_bound
import Theorems.hex_a8.hex_60.Thm_MetricTesting_Characterization_canonical_testers_exist

set_option autoImplicit false

open MetricTesting.Characterization

theorem solution (F : LocalData) (hP : TargetsNonempty F)
    (hmeas : PredicateMeasurable F) (ε : ℝ) (hε : 0 < ε) :
    (0 < removalModulus F ε → HasTester F ε (removalQueryBound F ε)) ∧
    (Extendable F → ∀ q : ℕ, HasTester F ε q →
      CanonicalTesters F ε (max F.k (2*q)) ∧
      ENNReal.ofReal (2 / (3 * (Nat.choose (max F.k (2*q)) F.k : ℝ))) ≤
        removalModulus F ε) ∧
    (Extendable F → (Removable F ↔ OneSidedTestable F)) := by
  refine ⟨removal_forward_tester F hP hmeas ε hε,
    fun hext q hq => ⟨canonical_testers_exist F hP hmeas hext ε hε q hq,
      tester_removal_bound F hP hext ε hε q hq⟩, fun hext => ⟨?_, ?_⟩⟩
  · intro hR δ hδ
    exact ⟨_, removal_forward_tester F hP hmeas δ hδ (hR δ hδ)⟩
  · intro hT δ hδ
    obtain ⟨q, hq⟩ := hT δ hδ
    refine lt_of_lt_of_le ?_ (tester_removal_bound F hP hext δ hδ q hq)
    have hc : (0 : ℝ) < (Nat.choose (max F.k (2*q)) F.k : ℝ) := by
      exact_mod_cast Nat.choose_pos (le_max_left _ _)
    exact ENNReal.ofReal_pos.mpr (by positivity)
