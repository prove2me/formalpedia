-- Prove2me | solution 1 for GlobalTheory.T.trace_unitriangularColumnVanishingIdempotent_eq_sum_derivatives
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T08:39:52.431795+00:00
-- url     : https://prove2.me/submissions/71b5288d-9427-481c-993d-c4731f3f8747

import Mathlib
import Definitions.hex_a8.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TraceUnitriangularColumnVanishingIdempotentEqSum
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_1e.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LabelDatum
import Definitions.hex_ae.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TraceUnitriangularColumnVanishingIdempotentEqSumStatement
import Theorems.hex_61.hex_09.Thm_P2M_GlobalTheory_GLq_ExactMult_tr_eJ__eq_sum_wh_der_107c63bd39a0


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.GLq Formalism.MainNotions.ArithmeticCylinders Polynomial
open scoped Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (g : ℕ) [Fact g.Prime] (ψ : AddChar (ZMod g) ℂ), ψ ≠ 1 → ∀ (N k : ℕ), 1 ≤ k → k < N → ∀ χ : Gn g N → ℂ, IsClass χ → tr (eJ' g N k ψ) χ = (∑ i ∈ Finset.range k, wh ψ (der ψ i χ) * ((g : ℂ) ^ (k - i) - (g : ℂ) ^ (k - i - 1))) + wh ψ (der ψ k χ) := by
  first | exact @GlobalTheory.GLq.ExactMult.tr_eJ'_eq_sum_wh_der | exact GlobalTheory.GLq.ExactMult.tr_eJ'_eq_sum_wh_der | (intros; apply GlobalTheory.GLq.ExactMult.tr_eJ'_eq_sum_wh_der <;> assumption)
end _root_.GlobalTheory.T
