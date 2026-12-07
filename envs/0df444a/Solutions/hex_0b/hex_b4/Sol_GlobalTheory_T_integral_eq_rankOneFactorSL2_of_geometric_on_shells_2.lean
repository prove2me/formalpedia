-- Prove2me | solution 2 for GlobalTheory.T.integral_eq_rankOneFactorSL2_of_geometric_on_shells
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:41:45.983479+00:00
-- url     : https://prove2.me/submissions/677d9249-11cb-41af-a900-d7d51a4e1238

import Mathlib
import Definitions.hex_a5.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralEqRankOneFactorSL2OfGeometricOnShells
import Mathlib
import Definitions.hex_d8.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConvUAbsU
import Definitions.hex_dd.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralEqRankOneFactorSL2OfGeometricOnShellsStatement
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_5d.hex_06.Thm_GlobalTheory_integral_geometric_shells


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.SatakeBound GlobalTheory.WeylCell Formalism.UG
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {X : Type} [MeasurableSpace X] (μ : Measure X) (q : ℕ), 2 ≤ q → ∀ (a : ℂ), ‖a‖ < 1 →
    ∀ (H : ℕ → Set X), (∀ j, MeasurableSet (H j)) → Monotone H → ⋃ j, H j = Set.univ →
    (∀ j, μ (H j) = (q : ENNReal) ^ j) → ∀ (F : X → ℂ), (∀ x ∈ H 0, F x = 1) →
    (∀ j x, x ∈ H (j + 1) → x ∉ H j → F x = (a / q) ^ (j + 1)) →
    Integrable F μ ∧ ∫ x, F x ∂μ = cSL q a ∧ ∫⁻ x, ‖F x‖ₑ ∂μ = ‖cSL q ((‖a‖ : ℝ) : ℂ)‖ₑ := by
  first | exact @GlobalTheory.integral_geometric_shells | exact GlobalTheory.integral_geometric_shells | (intros; apply GlobalTheory.integral_geometric_shells <;> assumption)
end _root_.GlobalTheory.T
