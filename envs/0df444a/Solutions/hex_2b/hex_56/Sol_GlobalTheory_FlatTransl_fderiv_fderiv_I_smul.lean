-- Prove2me | solution 1 for GlobalTheory.FlatTransl.fderiv_fderiv_I_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T11:05:49.298113+00:00
-- url     : https://prove2.me/submissions/84595993-b1a9-4a8b-982e-978dcef9b732

import Mathlib
import Definitions.hex_f0.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TranslationPreservesFlatFormStatement
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_b6.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MetricTranslationPullbackFlat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
noncomputable section
open GlobalTheory GlobalTheory.FlatTransl
open Filter Topology
variable {g : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
namespace GlobalTheory.FlatTransl
theorem _root_.solution {U : Set (Pt E g)} (hU : IsOpen U) {T : Pt E g → Pt E g}
    (hTd : DifferentiableOn ℂ T U) {P : Pt E g} (hP : P ∈ U)
    (hD : DifferentiableAt ℝ (fderiv ℝ T) P) (w c : Pt E g) :
    fderiv ℝ (fderiv ℝ T) P w (Complex.I • c) = Complex.I • fderiv ℝ (fderiv ℝ T) P w c := by
  have hev : (fun Q => fderiv ℝ T Q (Complex.I • c)) =ᶠ[𝓝 P]
      fun Q => Complex.I • fderiv ℝ T Q c := by
    filter_upwards [hU.mem_nhds hP] with Q hQ
    have hQd : DifferentiableAt ℂ T Q := (hTd Q hQ).differentiableAt (hU.mem_nhds hQ)
    rw [hQd.fderiv_restrictScalars ℝ]
    simp
  have h1 : HasFDerivAt (fun Q => fderiv ℝ T Q (Complex.I • c))
      ((fderiv ℝ (fderiv ℝ T) P).flip (Complex.I • c)) P := by
    simpa using hD.hasFDerivAt.clm_apply (hasFDerivAt_const (Complex.I • c) P)
  have h2 : HasFDerivAt (fun Q => Complex.I • fderiv ℝ T Q c)
      (Complex.I • (fderiv ℝ (fderiv ℝ T) P).flip c) P := by
    have := hD.hasFDerivAt.clm_apply (hasFDerivAt_const c P)
    simp only [ContinuousLinearMap.comp_zero, zero_add] at this
    exact this.const_smul Complex.I
  have := (h1.congr_of_eventuallyEq hev.symm).unique h2
  simpa using congrArg (fun L => L w) this
end GlobalTheory.FlatTransl
