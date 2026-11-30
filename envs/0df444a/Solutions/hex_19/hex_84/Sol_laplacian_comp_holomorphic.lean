-- Prove2me | solution 1 for laplacian_comp_holomorphic
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:10:22.45526+00:00
-- url     : https://prove2.me/submissions/63304dca-00b3-4956-9d74-e062472c22f6

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_36.hex_1a.Thm_IsHelmholtzOn_hasFDerivAt
public import Theorems.hex_a1.hex_b2.Thm_laplacian_eq_fderiv_fderiv_real
public import Theorems.hex_4c.hex_19.Thm_hasFDerivAt_holo
public import Theorems.hex_01.hex_ae.Thm_bilin_conformal

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
theorem _root_.solution {f : ℂ → ℝ} {G : ℂ → ℂ} {S : Set ℂ} (hS : IsOpen S) {z : ℂ}
    (hz : z ∈ S) (hG : DifferentiableOn ℂ G S) (hf : ContDiffAt ℝ 2 f (G z)) :
    Laplacian.laplacian (f ∘ G) z = ‖deriv G z‖ ^ 2 * Laplacian.laplacian f (G z) := by
  have hGd : ∀ y ∈ S, HasDerivAt G (deriv G y) y := fun y hy =>
    (hG.differentiableAt (hS.mem_nhds hy)).hasDerivAt
  have hG2 : HasDerivAt (deriv G) (deriv (deriv G) z) z :=
    ((hG.deriv hS).differentiableAt (hS.mem_nhds hz)).hasDerivAt
  have hfev : ∀ᶠ y in 𝓝 (G z), ContDiffAt ℝ 2 f y := hf.eventually (by simp)
  have hev : ∀ᶠ y in 𝓝 z, y ∈ S ∧ ContDiffAt ℝ 2 f (G y) :=
    Filter.Eventually.and (hS.mem_nhds hz) ((hGd z hz).continuousAt.tendsto.eventually hfev)
  -- first derivative near `z`
  have hfd1 : ∀ w : ℂ, (fun y => fderiv ℝ (f ∘ G) y w) =ᶠ[𝓝 z]
      fun y => fderiv ℝ f (G y) (w * deriv G y) := by
    intro w
    filter_upwards [hev] with y ⟨hyS, hyf⟩
    have h := (hyf.differentiableAt (by norm_num)).hasFDerivAt.comp y (hasFDerivAt_holo (hGd y hyS))
    rw [h.fderiv]
    simp
  -- the second derivative
  have hf1 : ContDiffAt ℝ 1 (fderiv ℝ f) (G z) := hf.fderiv_right (by norm_num)
  have hA : HasFDerivAt (fun y => fderiv ℝ f (G y))
      ((fderiv ℝ (fderiv ℝ f) (G z)).comp
        ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (deriv G z)).restrictScalars ℝ)) z :=
    (hf1.differentiableAt (by norm_num)).hasFDerivAt.comp z (hasFDerivAt_holo (hGd z hz))
  have hC2 : ContDiffAt ℝ 2 (f ∘ G) z := by
    have hGc : ContDiffAt ℝ 2 G z :=
      ((hG.contDiffOn hS (n := 2)).contDiffAt (hS.mem_nhds hz)).restrict_scalars ℝ
    exact hf.comp z hGc
  have hfd2 : ∀ v w : ℂ, fderiv ℝ (fderiv ℝ (f ∘ G)) z v w =
      fderiv ℝ (fderiv ℝ f) (G z) (v * deriv G z) (w * deriv G z) +
        fderiv ℝ f (G z) (w * (v * deriv (deriv G) z)) := by
    intro v w
    have hdiff : DifferentiableAt ℝ (fderiv ℝ (f ∘ G)) z :=
      (hC2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    have e1 : fderiv ℝ (fderiv ℝ (f ∘ G)) z v w = fderiv ℝ (fun y => fderiv ℝ (f ∘ G) y w) z v := by
      rw [fderiv_clm_apply hdiff (differentiableAt_const w)]
      simp
    have hu : HasFDerivAt (fun y => w * deriv G y)
        ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (w * deriv (deriv G) z)).restrictScalars ℝ)
        z := hasFDerivAt_holo (hG2.const_mul w)
    have h := hA.clm_apply hu
    rw [e1, (hfd1 w).fderiv_eq, h.fderiv]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.coe_comp', Function.comp_apply,
      ContinuousLinearMap.flip_apply, ContinuousLinearMap.coe_restrictScalars',
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.one_apply, smul_eq_mul]
    rw [add_comm]
    congr 2; ring
  rw [laplacian_eq_fderiv_fderiv_real, laplacian_eq_fderiv_fderiv_real, hfd2, hfd2]
  have hsym := hf.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField])
  have hb := bilin_conformal (fderiv ℝ (fderiv ℝ f) (G z)) (hsym 1 Complex.I) (deriv G z)
  have e2 : Complex.I * (Complex.I * deriv (deriv G) z) = -(1 * (1 * deriv (deriv G) z)) := by
    ring_nf; rw [Complex.I_sq]; ring
  rw [e2, map_neg, one_mul, ← hb]
  ring_nf
