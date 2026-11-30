-- Prove2me | solution 1 for GlobalTheory.T.schwartz_fourier_superposition
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T17:07:12.782133+00:00
-- url     : https://prove2.me/submissions/b9a23b31-93f8-443a-a7c1-ba408274a9f0

import Mathlib
import Definitions.hex_15.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzFourierSuperposition
import Mathlib
import Definitions.hex_43.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzFourierSuperpositionStatement
import Theorems.hex_18.hex_43.Thm_GlobalTheory_fourier_inversion_real_linear_forms


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] (ψ : SchwartzMap V ℂ),
    ∃ (m : ℕ) (A : EuclideanSpace ℝ (Fin m) →L[ℝ] (V →L[ℝ] ℝ)) (φ : EuclideanSpace ℝ (Fin m) → ℂ),
      Continuous φ ∧ (∀ n : ℕ, Integrable (fun w => (1 + ‖w‖) ^ n * ‖φ w‖)) ∧
      ∀ x, ψ x = ∫ w, φ w * Complex.exp ((A w x : ℂ) * Complex.I) := by
  first | exact @GlobalTheory.fourier_inversion_real_linear_forms | exact GlobalTheory.fourier_inversion_real_linear_forms | (intros; apply GlobalTheory.fourier_inversion_real_linear_forms <;> assumption)
end _root_.GlobalTheory.T
