-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WaveCurve.Decay.ct_two
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T00:54:00.867128+00:00
-- url     : https://prove2.me/submissions/e648bda6-3d3b-40dd-8bb5-dee0898f47a6

import Mathlib
import Definitions.hex_f0.hex_37.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_FriedrichsKernels_CalcSteps
import Definitions.hex_4e.hex_98.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FunctionalCalculusCurve
import Definitions.hex_ae.hex_a0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PaleyWienerDecay
import Theorems.hex_fb.hex_7a.Thm_GlobalTheory_CompanionTheory_WaveCurve_Decay_chj_add_two
import Theorems.hex_44.hex_ab.Thm_GlobalTheory_CompanionTheory_WaveCurve_Decay_ibp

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
theorem _root_.solution {φ : ℝ → ℝ} (h : Tst φ) (y : ℝ) :
    (y : ℂ) * ct φ y = ct (deriv (deriv φ)) y := by
  unfold ct
  rw [← integral_const_mul]
  have e : ∀ t, (y : ℂ) * ((φ t : ℂ) * chj 0 t y) = (φ t : ℂ) * chj (1 + 1) t y := by
    intro t
    rw [show chj (1 + 1) t y = chj (0 + 2) t y from rfl, chj_add_two 0]
    ring
  simp_rw [e]
  rw [ibp h 1 y, ibp h.deriv 0 y, neg_neg]
end GlobalTheory.CompanionTheory.WaveCurve.Decay
