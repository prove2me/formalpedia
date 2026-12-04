-- Prove2me | solution 1 for GlobalTheory.HolRead.Holo.differentiableAt_of_chart
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-04T03:19:57.731197+00:00
-- url     : https://prove2.me/submissions/14f62dcf-825e-4ae4-a9cf-1a0349c55344

import Mathlib
import Definitions.hex_36.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothReal
import Definitions.hex_69.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GramSchmidtFlagDomainOrthonormalFramesStatement
import Definitions.hex_47.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentiableOnFramesOfKilledNilpotentDerivativ
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.HolRead Filter
open scoped Topology Classical
open GlobalTheory GlobalTheory.HolRead GlobalTheory.HolRead.Holo
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
theorem solution (Φ : V → V) (G F : V → ℂ) (M : V →L[ℝ] ℂ)
    (hΦ : HasStrictFDerivAt Φ (ContinuousLinearMap.id ℝ V) 0) (hF : HasFDerivAt F M 0)
    (hGF : ∀ᶠ w in 𝓝 (0 : V), G (Φ w) = F w) (hM : ∀ v, M (Complex.I • v) = Complex.I * M v) :
    DifferentiableAt ℂ G (Φ 0) := by
  have hΦ' : HasStrictFDerivAt Φ ((ContinuousLinearEquiv.refl ℝ V : V ≃L[ℝ] V) : V →L[ℝ] V) 0 := by
    simpa using hΦ
  set g := hΦ'.localInverse Φ _ 0 with hg
  have hg0 : g (Φ 0) = 0 := hΦ'.localInverse_apply_image
  have hgd : HasFDerivAt g (((ContinuousLinearEquiv.refl ℝ V).symm : V ≃L[ℝ] V) : V →L[ℝ] V) (Φ 0) :=
    hΦ'.to_localInverse.hasFDerivAt
  have hFg : HasFDerivAt (fun y => F (g y)) (M.comp (((ContinuousLinearEquiv.refl ℝ V).symm : V ≃L[ℝ] V) : V →L[ℝ] V)) (Φ 0) := by
    have hF' : HasFDerivAt F M (g (Φ 0)) := by rw [hg0]; exact hF
    exact hF'.comp (Φ 0) hgd
  have hev : (fun y => G y) =ᶠ[𝓝 (Φ 0)] (fun y => F (g y)) := by
    have h1 := hΦ'.eventually_right_inverse
    have h2 : ∀ᶠ y in 𝓝 (Φ 0), G (Φ (g y)) = F (g y) := hΦ'.localInverse_tendsto.eventually hGF
    filter_upwards [h1, h2] with y hy1 hy2
    rw [← hy2, hy1]
  have hG : HasFDerivAt G M (Φ 0) := by
    have := hFg.congr_of_eventuallyEq hev
    simpa using this
  have hsmul : ∀ (c : ℂ) (v : V), M (c • v) = c • M v := by
    intro c v
    have hc : c • v = (c.re : ℝ) • v + (c.im : ℝ) • (Complex.I • v) := by
      rw [← Complex.coe_smul, ← Complex.coe_smul, smul_smul, ← add_smul]
      congr 1
      exact (Complex.re_add_im c).symm
    rw [hc, M.map_add, M.map_smul, M.map_smul, hM, Complex.real_smul, Complex.real_smul, smul_eq_mul]
    conv_rhs => rw [← Complex.re_add_im c]
    ring
  let M' : V →L[ℂ] ℂ :=
    { toFun := M
      map_add' := M.map_add
      map_smul' := hsmul
      cont := M.continuous }
  have hM' : M'.restrictScalars ℝ = M := by ext v; rfl
  exact (hasFDerivAt_of_restrictScalars ℝ hG hM').differentiableAt
