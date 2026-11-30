-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WaveCurve.Decay.chj_cont
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T00:04:35.033666+00:00
-- url     : https://prove2.me/submissions/d9881d77-deee-4d59-a122-4db675a763c8

import Mathlib
import Definitions.hex_f0.hex_37.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_FriedrichsKernels_CalcSteps
import Definitions.hex_4e.hex_98.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FunctionalCalculusCurve
import Definitions.hex_ae.hex_a0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PaleyWienerDecay
import Theorems.hex_ee.hex_c9.Thm_GlobalTheory_CompanionTheory_WaveCurve_chj_hasDerivAt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
open scoped ZeroAtInfty ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WaveCurve GlobalTheory.CompanionTheory.WaveCurve.Decay
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Fc GlobalTheory.CompanionTheory.WaveCurve
local notation "sg(" y ")" => (((y : ℝ) : ℂ) ^ (1 / 2 : ℂ))
namespace GlobalTheory.CompanionTheory.WaveCurve.Decay
theorem _root_.solution (j : ℕ) (y : ℝ) : Continuous fun t => chj j t y :=
  continuous_iff_continuousAt.2 fun t => (chj_hasDerivAt j t y).continuousAt
end GlobalTheory.CompanionTheory.WaveCurve.Decay
