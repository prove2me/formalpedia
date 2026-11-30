-- Prove2me | solution 1 for GlobalTheory.ThetaMetSmooth.p_smooth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T13:52:37.199588+00:00
-- url     : https://prove2.me/submissions/9c9fcc57-751d-4b0d-a588-9525906c314b

import Mathlib
import Definitions.hex_fd.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReQuad
import Definitions.hex_a6.hex_9b.Def_ReciprocityTheory_AnalyticForms_AnalyticCharts_Osgood
import Definitions.hex_70.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodQuadraticFormsSmooth
import Theorems.hex_c1.hex_86.Thm_GlobalTheory_ThetaMetSmooth_inv_smooth
import Theorems.hex_06.hex_9b.Thm_GlobalTheory_ThetaMetSmooth_zim_smooth

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.ThetaMet
open scoped Real ContDiff
noncomputable section
open GlobalTheory GlobalTheory.ThetaMetSmooth
variable {g : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
namespace GlobalTheory.ThetaMetSmooth
theorem _root_.solution {B : Set E} {τ : E → Matrix (Fin g) (Fin g) ℂ} (hτ : IsPeriodMap B τ) (i : Fin g) :
    ContDiffOn ℝ ∞ (fun P : Pt E g => ((fun k => (P.2 k).im) ᵥ* ((τ P.1).map Complex.im)⁻¹) i) (cov B g) := by
  simp only [vecMul, dotProduct]
  exact ContDiffOn.sum fun k _ => (zim_smooth k).contDiffOn.mul (inv_smooth hτ k i)
end GlobalTheory.ThetaMetSmooth
