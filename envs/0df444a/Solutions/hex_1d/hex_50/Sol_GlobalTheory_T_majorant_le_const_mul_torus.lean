-- Prove2me | solution 1 for GlobalTheory.T.majorant_le_const_mul_torus
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:47:07.114031+00:00
-- url     : https://prove2.me/submissions/a7de1fc1-e71b-44b4-a4df-4c9eac8d2b86

import Mathlib
import Definitions.hex_17.hex_f1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MajorantLeConstMulTorus
import Mathlib
import Definitions.hex_ae.hex_88.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_GammaSplitting_UnipotentTateFunctionalEquation
import Definitions.hex_e2.hex_25.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MajorantScaled
import Definitions.hex_4a.hex_80.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralKernelUniformBound
import Definitions.hex_34.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MajorantLeSumSwap
import Definitions.hex_95.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TateLocalL1
import Definitions.hex_63.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AestronglyMeasurableWhittakerDiagUnits
import Definitions.hex_a0.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Ga
import Definitions.hex_8d.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MajorantLeConstMulTorusStatement
import Theorems.hex_ce.hex_c0.Thm_GlobalTheory_CompanionTheory_PerUC_GxLe_gx_le_ga


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ σ : ℝ, 0 < σ → σ < 1 → ∃ (C : ℝ) (N₀ : ℕ), ∀ N ≥ N₀, ∀ h : Ad3.K.LC.M22, ‖h 1 0‖ ≤ ‖h 0 0‖ → GlobalTheory.CompanionTheory.MajC.dt h ≠ 0 →
    GlobalTheory.CompanionTheory.PerUC.gx σ N h ≤ C * GlobalTheory.CompanionTheory.PerUC.ga σ 4 h := by
  first | exact @GlobalTheory.CompanionTheory.PerUC.GxLe.gx_le_ga | exact GlobalTheory.CompanionTheory.PerUC.GxLe.gx_le_ga | (intros; apply GlobalTheory.CompanionTheory.PerUC.GxLe.gx_le_ga <;> assumption)
end _root_.GlobalTheory.T
