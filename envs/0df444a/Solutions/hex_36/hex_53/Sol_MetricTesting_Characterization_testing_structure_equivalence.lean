-- Prove2me | solution 1 for MetricTesting.Characterization.testing_structure_equivalence
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T14:52:54.697505+00:00
-- url     : https://prove2.me/submissions/21a7fede-4784-49fa-8aae-1f2bf0dee658

import Theorems.hex_78.hex_0d.Thm_MetricTesting_Characterization_structural_removability_equivalence
import Theorems.hex_7f.hex_46.Thm_MetricTesting_Characterization_removal_forward_tester
import Theorems.hex_a6.hex_b9.Thm_MetricTesting_Characterization_tester_removal_bound

set_option autoImplicit false

open MetricTesting.Characterization

theorem solution (F : LocalData) (hP : TargetsNonempty F)
    (hext : Extendable F) (hmeas : PredicateMeasurable F) :
    (OneSidedTestable F ↔ Removable F) ∧
      (Removable F ↔ CompletionStable F ∧ PackingAmplification F) := by
  refine ⟨⟨fun hT ε hε => ?_, fun hR ε hε => ⟨_, removal_forward_tester F hP hmeas ε hε (hR ε hε)⟩⟩,
    structural_removability_equivalence F hP⟩
  obtain ⟨q, hq⟩ := hT ε hε
  refine lt_of_lt_of_le ?_ (tester_removal_bound F hP hext ε hε q hq)
  have hc : (0 : ℝ) < (Nat.choose (max F.k (2*q)) F.k : ℝ) := by
    exact_mod_cast Nat.choose_pos (le_max_left _ _)
  exact ENNReal.ofReal_pos.mpr (by positivity)
