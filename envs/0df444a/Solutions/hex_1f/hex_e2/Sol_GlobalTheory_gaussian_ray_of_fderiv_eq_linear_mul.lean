-- Prove2me | solution 1 for GlobalTheory.gaussian_ray_of_fderiv_eq_linear_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T13:13:48.701662+00:00
-- url     : https://prove2.me/submissions/fb624332-40dc-41ab-b7ae-aea2a79a9f7c

import Mathlib
import Definitions.hex_86.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzLogDerivativeGaussian

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : V → ℂ) (hf : Differentiable ℝ f) (P : V → V →ₗ[ℝ] ℂ)
    (hP : ∀ x α, fderiv ℝ f x α = P α x * f x) (x : V) (t : ℝ) :
    f (t • x) = f 0 * Complex.exp ((t : ℂ) ^ 2 / 2 * P x x) := by
  have hg : ∀ s : ℝ, HasDerivAt (fun s : ℝ => f (s • x)) ((s : ℂ) * P x x * f (s • x)) s := by
    intro s
    have h1 : HasDerivAt (fun s : ℝ => s • x) x s := by
      simpa using (hasDerivAt_id s).smul_const x
    have h2 := (hf (s • x)).hasFDerivAt.comp_hasDerivAt s h1
    rw [hP, map_smul, Complex.real_smul] at h2
    exact h2
  have he : ∀ s : ℝ, HasDerivAt (fun s : ℝ => Complex.exp (-((s : ℂ) ^ 2 / 2 * P x x)))
      (Complex.exp (-((s : ℂ) ^ 2 / 2 * P x x)) * (-((s : ℂ) * P x x))) s := by
    intro s
    have h0 : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 s := Complex.ofRealCLM.hasDerivAt
    have h1 : HasDerivAt (fun s : ℝ => -((s : ℂ) ^ 2 / 2 * P x x)) (-((s : ℂ) * P x x)) s := by
      have h2 := ((((h0.mul h0)).div_const 2).mul_const (P x x)).neg
      have e : (fun s : ℝ => -((s : ℂ) ^ 2 / 2 * P x x)) =
          -fun y : ℝ => ((fun s : ℝ => (s : ℂ)) * fun s : ℝ => (s : ℂ)) y / 2 * P x x := by
        ext s; simp [sq]
      rw [e]
      exact h2.congr_deriv (by ring)
    exact h1.cexp
  have hd : ∀ s : ℝ, HasDerivAt
      (fun s : ℝ => f (s • x) * Complex.exp (-((s : ℂ) ^ 2 / 2 * P x x))) 0 s := by
    intro s
    exact ((hg s).mul (he s)).congr_deriv (by ring)
  have hc := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) t 0
  simp only [zero_smul, Complex.ofReal_zero] at hc
  have hc' : f (t • x) * Complex.exp (-((t : ℂ) ^ 2 / 2 * P x x)) = f 0 := by
    simpa using hc
  rw [← hc', mul_assoc, ← Complex.exp_add]
  simp
end GlobalTheory
