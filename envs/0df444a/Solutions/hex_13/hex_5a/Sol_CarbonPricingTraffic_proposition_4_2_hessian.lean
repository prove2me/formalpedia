-- Prove2me | solution 1 for CarbonPricingTraffic.proposition_4_2_hessian
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T00:05:55.270551+00:00
-- url     : https://prove2.me/submissions/ac31f363-e5ce-4583-b551-f5532f642ed9

import Mathlib

theorem solution {P : Type} [Fintype P] (Ψ : (P → ℝ) → ℝ)
    (DΨ : (P → ℝ) → ((P → ℝ) →L[ℝ] ℝ)) (g : (P → ℝ) → (P → ℝ))
    (Jg : (P → ℝ) → ((P → ℝ) →L[ℝ] (P → ℝ)))
    (hΨ : ∀ x, HasFDerivAt Ψ (DΨ x) x) (hgrad : ∀ x v, DΨ x v = g x ⬝ᵥ v)
    (hg : ∀ x, HasFDerivAt g (Jg x) x) (hconv : ConvexOn ℝ Set.univ Ψ) :
    (∀ x u v, Jg x u ⬝ᵥ v = Jg x v ⬝ᵥ u) ∧ ∀ x v, 0 ≤ Jg x v ⬝ᵥ v := by
  classical
  set B : (P → ℝ) →L[ℝ] ((P → ℝ) →L[ℝ] ℝ) :=
    ∑ p, (ContinuousLinearMap.proj p : (P → ℝ) →L[ℝ] ℝ).smulRight
      (ContinuousLinearMap.proj p : (P → ℝ) →L[ℝ] ℝ) with hB
  have hBapp : ∀ w v : P → ℝ, B w v = w ⬝ᵥ v := by
    intro w v
    simp [hB, ContinuousLinearMap.sum_apply, dotProduct]
  have hDΨ : DΨ = fun y => B (g y) := by
    funext y; ext v; rw [hgrad, hBapp]
  refine ⟨fun x u v => ?_, fun x v => ?_⟩
  · have hD2 : HasFDerivAt DΨ (B.comp (Jg x)) x := by
      rw [hDΨ]; exact B.hasFDerivAt.comp x (hg x)
    have := second_derivative_symmetric (f := Ψ) hΨ hD2 u v
    simpa [hBapp] using this
  · have hγ : ∀ t : ℝ, HasDerivAt (fun s : ℝ => x + s • v) v t := by
      intro t
      simpa using ((hasDerivAt_id t).smul_const v).const_add x
    have hφ : ∀ t : ℝ, HasDerivAt (fun s : ℝ => Ψ (x + s • v)) (g (x + t • v) ⬝ᵥ v) t := by
      intro t
      have hD : HasFDerivAt Ψ (DΨ (x + t • v)) ((fun s : ℝ => x + s • v) t) := hΨ _
      have := hD.comp_hasDerivAt t (hγ t)
      rw [hgrad] at this
      simpa [Function.comp_def] using this
    have hψ : HasDerivAt (fun s : ℝ => g (x + s • v) ⬝ᵥ v) (Jg x v ⬝ᵥ v) 0 := by
      have hD : HasFDerivAt g (Jg x) ((fun s : ℝ => x + s • v) 0) := by simpa using hg x
      have hgγ := hD.comp_hasDerivAt 0 (hγ 0)
      have hcomp : ∀ p, HasDerivAt (fun s : ℝ => g (x + s • v) p * v p) (Jg x v p * v p) 0 :=
        fun p => ((hasDerivAt_pi.mp hgγ) p).mul_const (v p)
      have := HasDerivAt.fun_sum (u := Finset.univ) (fun p _ => hcomp p)
      simpa [dotProduct] using this
    have hφc : ConvexOn ℝ Set.univ (fun s : ℝ => Ψ (x + s • v)) := by
      refine ⟨convex_univ, fun s _ t _ a b ha hb hab => ?_⟩
      have e : x + (a • s + b • t) • v = a • (x + s • v) + b • (x + t • v) := by
        obtain rfl : a = 1 - b := by linarith
        ext i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      simp only
      rw [e]
      exact hconv.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab
    have hmono := hφc.monotoneOn_deriv (fun t _ => (hφ t).differentiableAt)
    have hderiv : deriv (fun s : ℝ => Ψ (x + s • v)) = fun t => g (x + t • v) ⬝ᵥ v :=
      funext fun t => (hφ t).deriv
    rw [hderiv] at hmono
    exact hψ.nonneg_of_monotone (monotoneOn_univ.mp hmono)
