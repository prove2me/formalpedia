-- Prove2me | solution 1 for RandomStreamCI.CodeIntersection.exponential_quantum_space_advantage
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T23:03:03.193737+00:00
-- url     : https://prove2.me/submissions/7f65b536-6ad3-4ad2-977a-43e7a73bd249
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_e7.hex_4e.Def_RandomStreamCI_CodeIntersection_Separation
import Theorems.hex_2b.hex_9e.Thm_RandomStreamCI_CodeIntersection_explicit_folded_codes
import Theorems.hex_8d.hex_63.Thm_RandomStreamCI_CodeIntersection_classical_lower_bound
import Theorems.hex_1a.hex_ec.Thm_RandomStreamCI_CodeIntersection_quantum_upper_bound

noncomputable section

open RandomStreamCI.CodeIntersection
open scoped BigOperators

attribute [local instance] Classical.propDecidable

/-- Theorem 1, p. 2, in the full formal strength of Theorems 18 and 28. Existence of the explicit folded family is a conclusion. -/
theorem solution :
    ∃ F : CodeFamily, FamilyProperties F (1 / 4) (1 / 2) ∧ ClassicalHard F ∧ QuantumEasy F := by
  have hc : (0 : ℝ) < 1 / 4 := by norm_num
  have hcc : (1 / 4 : ℝ) < 1 / 2 := by norm_num
  have hc' : (1 / 2 : ℝ) < 1 := by norm_num
  obtain ⟨F, hF⟩ := explicit_folded_codes (1 / 4) (1 / 2) hc hcc hc'
  exact ⟨F, hF, classical_lower_bound F (1 / 4) (1 / 2) hc hcc hc' hF,
    quantum_upper_bound F (1 / 4) (1 / 2) hc hcc hc' hF⟩
