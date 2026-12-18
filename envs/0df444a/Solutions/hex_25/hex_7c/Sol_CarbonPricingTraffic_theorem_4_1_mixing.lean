-- Prove2me | solution 1 for CarbonPricingTraffic.theorem_4_1_mixing
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T23:00:38.255502+00:00
-- url     : https://prove2.me/submissions/00cc8a5d-8158-4eaf-876d-6a977ae92859

import Mathlib

theorem solution {X J : Type} [AddCommGroup X] [Module ℝ X] (F : Set X)
    (hF : Convex ℝ F) (h : J → X → ℝ) (hconv : ∀ j, ConvexOn ℝ F (h j)) (N : Set J)
    (x z : X) (hx : x ∈ F) (hz : z ∈ F) (hzfeas : ∀ j, h j z ≤ 0) (hxfeas : ∀ j, h j x ≤ 0)
    (hxstrict : ∀ j ∈ N, h j x < 0) (θ : ℝ) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    θ • x + (1 - θ) • z ∈ F ∧ (∀ j, h j (θ • x + (1 - θ) • z) ≤ 0) ∧
      ∀ j ∈ N, h j (θ • x + (1 - θ) • z) < 0 := by
  have h1θ : 0 ≤ 1 - θ := by linarith
  have hsum : θ + (1 - θ) = 1 := by ring
  have hbound : ∀ j, h j (θ • x + (1 - θ) • z) ≤ θ * h j x + (1 - θ) * h j z := fun j => by
    simpa [smul_eq_mul] using (hconv j).2 hx hz hθ0.le h1θ hsum
  refine ⟨hF hx hz hθ0.le h1θ hsum, fun j => ?_, fun j hj => ?_⟩
  · have := hbound j
    nlinarith [hxfeas j, hzfeas j]
  · have := hbound j
    have := hxstrict j hj
    nlinarith [hzfeas j]
