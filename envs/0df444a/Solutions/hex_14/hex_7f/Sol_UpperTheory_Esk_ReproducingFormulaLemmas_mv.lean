-- Prove2me | solution 1 for UpperTheory.Esk.ReproducingFormulaLemmas.mv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T00:14:19.389101+00:00
-- url     : https://prove2.me/submissions/f704f2fd-dcae-46b1-96f9-701b2bd050c2

import Definitions.hex_b5.hex_8d.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_ComplexMinusRealLineMeasureCoordinates
import Definitions.hex_31.hex_8f.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_ExtendMatrixByIdentityAlongIndicesMul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Real
open scoped ENNReal NNReal ComplexConjugate
open UpperTheory UpperTheory.Esk UpperTheory.Esk.ReproducingFormulaLemmas
open UpperTheory.Esk
namespace UpperTheory.Esk.ReproducingFormulaLemmas
theorem _root_.solution {G : ℂ → ℂ} {r : ℝ} (hr : 0 < r) (hG : DiffContOnCl ℂ G (Metric.ball 0 r)) :
    ∫ θ in Set.Ioo (-π) π, G (circleMap 0 r θ) = 2 * (π : ℂ) * G 0 := by
  have h1 := (show DiffContOnCl ℂ G (Metric.ball 0 |r|) by rwa [abs_of_pos hr]).circleAverage
  have hper : Function.Periodic (fun θ => G (circleMap 0 r θ)) (2 * π) := by
    intro θ
    show G (circleMap 0 r (θ + 2 * π)) = G (circleMap 0 r θ)
    rw [periodic_circleMap 0 r θ]
  have h2 := hper.intervalIntegral_add_eq (-π) 0
  have e1 : -π + 2 * π = π := by ring
  rw [e1, zero_add] at h2
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith [pi_pos]), h2]
  rw [Real.circleAverage_def, Complex.real_smul] at h1
  rw [← h1]
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
  push_cast
  field_simp
end UpperTheory.Esk.ReproducingFormulaLemmas
