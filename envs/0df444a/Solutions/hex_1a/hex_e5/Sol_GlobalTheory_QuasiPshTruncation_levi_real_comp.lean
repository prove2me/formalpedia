-- Prove2me | solution 1 for GlobalTheory.QuasiPshTruncation.levi_real_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T11:35:19.550559+00:00
-- url     : https://prove2.me/submissions/67ce0ee2-07bb-412e-9b6a-093d8a37768e

import Mathlib
import Definitions.hex_8d.hex_a6.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IsPotentialPullbackStatement
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_f0.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothAbsOfLeAbs
import Definitions.hex_5b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PshExtensionOffClosedSet

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.QuasiPshTruncation
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open Filter Topology
open scoped ContDiff
noncomputable section
variable {ι : Type*} [Fintype ι]
namespace GlobalTheory.QuasiPshTruncation
theorem _root_.solution {f : (ι → ℂ) → ℝ} {g : ℝ → ℝ} {z : ι → ℂ} (hf : ContDiffAt ℝ 2 f z)
    (hg : ContDiff ℝ 2 g) (w : ι → ℂ) :
    levi (g ∘ f) z w = deriv g (f z) * levi f z w +
      deriv (deriv g) (f z) * ((fderiv ℝ f z w) ^ 2 + (fderiv ℝ f z (Complex.I • w)) ^ 2) / 4 := by
  have hf' : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) z) z :=
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have hgd : Differentiable ℝ g := hg.differentiable (by norm_num)
  have hg1 : ContDiff ℝ 1 (deriv g) := ((contDiff_succ_iff_deriv (n := 1)).1 hg).2.2
  have hg2 : HasDerivAt (deriv g) (deriv (deriv g) (f z)) (f z) :=
    ((hg1.differentiable (by norm_num)) (f z)).hasDerivAt
  have hfd : HasFDerivAt f (fderiv ℝ f z) z := (hf.differentiableAt (by norm_num)).hasFDerivAt
  have hc : HasFDerivAt (deriv g ∘ f) (deriv (deriv g) (f z) • fderiv ℝ f z) z :=
    hg2.comp_hasFDerivAt z hfd
  have hev : fderiv ℝ (g ∘ f) =ᶠ[𝓝 z] (deriv g ∘ f) • fderiv ℝ f := by
    filter_upwards [hf.eventually (by simp)] with y hy
    exact ((hgd (f y)).hasDerivAt.comp_hasFDerivAt y
      (hy.differentiableAt (by norm_num)).hasFDerivAt).fderiv
  have hD := ((hc.smul hf').congr_of_eventuallyEq hev).fderiv
  unfold levi
  rw [hD]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply, smul_eq_mul, Function.comp_apply]
  ring
end GlobalTheory.QuasiPshTruncation
