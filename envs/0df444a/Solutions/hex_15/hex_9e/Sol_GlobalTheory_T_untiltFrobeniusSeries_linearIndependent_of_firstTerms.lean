-- Prove2me | solution 1 for GlobalTheory.T.untiltFrobeniusSeries_linearIndependent_of_firstTerms
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T14:00:43.735951+00:00
-- url     : https://prove2.me/submissions/6c6e75e8-fe8a-46e6-9cc7-5ed5a6f8dadb

import Mathlib
import Definitions.hex_78.hex_47.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UntiltFrobeniusSeriesLinearIndependentOfFirstTer
import Definitions.hex_db.hex_37.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ImportsAlt
import Definitions.hex_f9.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UntiltFrobeniusSeriesLinearIndependentOfFirstTerStatement
import Theorems.hex_f8.hex_00.Thm_GlobalTheory_PSer_Lam_indep_of_first_terms


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.Per GlobalTheory.PSer
open scoped Formalism.Per
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (h d : ℕ) (r : ℝ) (y : Fin d → ℕ → Fl l), 2 ≤ h → 0 ≤ r → r < 1 → (∀ a k, ‖sh (y a k)‖ ≤ r) → (∀ n : Fin d → ℕ, ‖sh (∑ a, n a • y a 0)‖ ≤ r ^ l ^ h → ∀ a, l ∣ n a) → ∀ c : Fin d → ℚ_[l], (∀ j : ℕ, j < 2 → ∑ a, algebraMap ℚ_[l] ℂ_[l] (c a) * abelian₂ h j (y a) = 0) → c = 0 := by
  first | exact @GlobalTheory.PSer.Lam_indep_of_first_terms | exact GlobalTheory.PSer.Lam_indep_of_first_terms | (intros; apply GlobalTheory.PSer.Lam_indep_of_first_terms <;> assumption)
end _root_.GlobalTheory.T
