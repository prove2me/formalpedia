-- Prove2me | solution 1 for GlobalTheory.T.exists_sorted_normalized_orthBasis_complexPAdic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T17:07:21.971994+00:00
-- url     : https://prove2.me/submissions/fc566b65-560d-482f-8d6f-df82027c290b

import Mathlib
import Definitions.hex_21.hex_98.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSortedNormalizedOrthBasisComplexPAdic
import Definitions.hex_db.hex_37.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ImportsAlt
import Definitions.hex_50.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSortedNormalizedOrthBasisComplexPAdicStatement
import Theorems.hex_ee.hex_49.Thm_GlobalTheory_PMonE_OrthBasis_exists_orthBasis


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
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (h : ℕ) (μ : Fin h → ℂ_[l]), (∀ c : Fin h → ℚ_[l], ∑ j, algebraMap ℚ_[l] ℂ_[l] (c j) * μ j = 0 → c = 0) → ∃ (P : Matrix (Fin h) (Fin h) ℚ_[l]) (μ' : Fin h → ℂ_[l]), P.det ≠ 0 ∧ (∀ i, μ' i = ∑ j, algebraMap ℚ_[l] ℂ_[l] (P i j) * μ j) ∧ (∀ i, μ' i ≠ 0 ∧ ‖μ' i‖ ≤ 1) ∧ Antitone (fun i => ‖μ' i‖) ∧ (∀ i j, ‖μ' i‖ < l * ‖μ' j‖) ∧ ∀ (c : Fin h → ℚ_[l]) (j : Fin h), ‖c j‖ * ‖μ' j‖ ≤ ‖∑ i, algebraMap ℚ_[l] ℂ_[l] (c i) * μ' i‖ := by
  first | exact @GlobalTheory.PMonE.OrthBasis.exists_orthBasis | exact GlobalTheory.PMonE.OrthBasis.exists_orthBasis | (intros; apply GlobalTheory.PMonE.OrthBasis.exists_orthBasis <;> assumption)
end _root_.GlobalTheory.T
