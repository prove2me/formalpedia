-- Prove2me | solution 1 for GlobalTheory.ddc_re_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:46:50.637596+00:00
-- url     : https://prove2.me/submissions/be63dac5-49a3-42c1-84d6-6ffdb4053300

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_e4.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogNormSqHolomorphicPluriharmonic

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff Topology
noncomputable section
open GlobalTheory
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g : ℕ}
namespace GlobalTheory
theorem _root_.solution {f : Pt E g → ℂ} {P : Pt E g} (hf : AnalyticAt ℂ f P) (v w : Pt E g) :
    ddc (fun Q => (f Q).re) P v w = 0 := by
  have hev : ∀ᶠ Q in 𝓝 P, AnalyticAt ℂ f Q := hf.eventually_analyticAt
  have key : ∀ z : Pt E g, (fun Q => fderiv ℝ (fun Q => (f Q).re) Q (Complex.I • z)) =ᶠ[𝓝 P]
      fun Q => -(fderiv ℂ f Q z).im := by
    intro z
    filter_upwards [hev] with Q hQ
    have hd : HasFDerivAt f (fderiv ℂ f Q) Q := hQ.differentiableAt.hasFDerivAt
    have hr : HasFDerivAt (fun Q => (f Q).re)
        (Complex.reCLM.comp ((fderiv ℂ f Q).restrictScalars ℝ)) Q :=
      Complex.reCLM.hasFDerivAt.comp Q (hd.restrictScalars ℝ)
    rw [hr.fderiv]
    simp
  set D := fderiv ℂ (fderiv ℂ f) P
  have hD : ∀ z : Pt E g, HasFDerivAt (fun Q => -(fderiv ℂ f Q z).im)
      (-(Complex.imCLM.comp (((ContinuousLinearMap.apply ℂ ℂ z).comp D).restrictScalars ℝ))) P := by
    intro z
    have h2 : HasFDerivAt (fderiv ℂ f) D P := hf.fderiv.differentiableAt.hasFDerivAt
    have h3 := (ContinuousLinearMap.apply ℂ ℂ z).hasFDerivAt.comp P h2
    exact (Complex.imCLM.hasFDerivAt.comp P (h3.restrictScalars ℝ)).neg
  have hsymm : IsSymmSndFDerivAt ℂ f P := (hf.contDiffAt (n := ω)).isSymmSndFDerivAt le_top
  unfold ddc
  rw [(key v).fderiv_eq, (key w).fderiv_eq, (hD v).fderiv, (hD w).fderiv]
  simp only [ContinuousLinearMap.neg_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.apply_apply, Complex.imCLM_apply]
  rw [hsymm w v]
  ring
end GlobalTheory
