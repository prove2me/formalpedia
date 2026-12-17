-- Prove2me | solution 1 for GlobalTheory.JacLineSplit.map_eig
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-14T05:19:30.00718+00:00
-- url     : https://prove2.me/submissions/7a462f5b-1c1a-4754-9dea-7077a001cef0

import Mathlib
set_option maxHeartbeats 400000

noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology
variable {Φ I G : Type} [AddCommGroup Φ] [Module ℂ Φ] [AddCommGroup I] [Module ℂ I] [Group G]

theorem solution (π : Representation ℂ G I) (P : Φ →ₗ[ℂ] I) (q s : G) (C : ℂ) {φa φ₁ : Φ} {fa : I}
    (hPa : P φa = π q fa) (h1 : P φ₁ = π (q * s * q⁻¹) (P φa)) : P (φ₁ - C • φa) = π q (π s fa - C • fa) := by
  first
  | (aesop; done)
  | (simp; done)
  | omega
  | (norm_num; done)
  | positivity
  | decide
