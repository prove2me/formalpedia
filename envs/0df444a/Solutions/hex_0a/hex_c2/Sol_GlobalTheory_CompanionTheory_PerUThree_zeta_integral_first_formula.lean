-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PerUThree.zeta_integral_first_formula
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T15:09:26.412771+00:00
-- url     : https://prove2.me/submissions/a8e68bda-5da1-473b-9dfc-c9e48410e3dc

import Mathlib
import Definitions.hex_f7.hex_2f.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealGammaLimits_UnipotentTateFunctionalEquation
import Definitions.hex_d3.hex_48.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealGammaLimits_FunctionalEquationGL2GL1Complex
import Definitions.hex_d8.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ValMeasurableEmbedding
import Definitions.hex_d3.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PeriodUnipotentThirdPart
import Theorems.hex_3d.hex_84.Thm_GlobalTheory_CompanionTheory_PerUThree_cr_sub_one
import Theorems.hex_bc.hex_3a.Thm_GlobalTheory_CompanionTheory_TateR_integral_mulR


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Complex Ad3 Ad3.LR Ad3.LR.C
open scoped FourierTransform SchwartzMap RealInnerProductSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PerUThree
namespace GlobalTheory.CompanionTheory.PerUThree
theorem _root_.solution (Q : ℝ → ℂ) (e : Bool) (s : ℂ) : z1 Q e s = ∫ w, cr e (s - 1) w * Q w := by
  have h1 : z1 Q e s = ∫ a : ℝˣ, (fun x : ℝ => Q x * cr e s x) a ∂mulR := rfl
  rw [h1, GlobalTheory.CompanionTheory.TateR.integral_mulR (fun x : ℝ => Q x * cr e s x)]
  refine integral_congr_ae ?_
  filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with w hw
  rw [← cr_sub_one e s hw]
  ring
end GlobalTheory.CompanionTheory.PerUThree
