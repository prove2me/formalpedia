-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TateR.gaussEven
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:27:25.995028+00:00
-- url     : https://prove2.me/submissions/6fc9a193-916d-44dc-9453-e11b7d84d4b6

import Mathlib
import Definitions.hex_d3.hex_48.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealGammaLimits_FunctionalEquationGL2GL1Complex
import Definitions.hex_3d.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArchimedeanTateIntegralStatement
import Definitions.hex_d8.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ValMeasurableEmbedding
import Definitions.hex_86.hex_26.Def_GroundTheory_GlobalFields_TateThesis_Gaussian
import Definitions.hex_de.hex_84.Def_GroundTheory_GlobalFields_TateThesis_GaussianSchwartz
import Definitions.hex_0d.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RealTateLocalFactor
import Theorems.hex_f9.hex_3c.Thm_GlobalTheory_CompanionTheory_TateR_tate_zeta_gaussian
import Theorems.hex_9a.hex_0e.Thm_GlobalTheory_CompanionTheory_TateR_gaussS_coe
import Theorems.hex_d0.hex_bb.Thm_GroundTheory_Global_fourier_realGaussian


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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TateR
namespace GlobalTheory.CompanionTheory.TateR
theorem _root_.solution : ∃ g : SchwartzMap ℝ ℂ, ∀ s : ℂ, 0 < s.re →
    z1 g false s = Gammaℝ s ∧ z1 (SchwartzMap.fourierTransformCLM ℂ g) false s = Gammaℝ s := by
  refine ⟨GroundTheory.Global.gaussianSchwartz ℝ, fun s hs => ?_⟩
  have h : ((SchwartzMap.fourierTransformCLM ℂ (GroundTheory.Global.gaussianSchwartz ℝ) : SchwartzMap ℝ ℂ) : ℝ → ℂ)
      = GroundTheory.Global.realGaussian := by
    rw [SchwartzMap.fourierTransformCLM_apply, SchwartzMap.fourier_coe, gaussS_coe,
      GroundTheory.Global.fourier_realGaussian]
  rw [h, gaussS_coe]
  exact ⟨tate_zeta_gaussian s hs, tate_zeta_gaussian s hs⟩
end GlobalTheory.CompanionTheory.TateR
