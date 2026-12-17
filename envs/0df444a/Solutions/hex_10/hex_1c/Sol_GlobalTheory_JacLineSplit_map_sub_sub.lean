-- Prove2me | solution 1 for GlobalTheory.JacLineSplit.map_sub_sub
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-14T05:19:28.644009+00:00
-- url     : https://prove2.me/submissions/12661d68-5537-4b15-9410-c04c842d571e

import Mathlib
set_option maxHeartbeats 400000

noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology
variable {Φ I G : Type} [AddCommGroup Φ] [Module ℂ Φ] [AddCommGroup I] [Module ℂ I] [Group G]

theorem solution (π : Representation ℂ G I) (P : Φ →ₗ[ℂ] I) (q : G) {φ φa φb : Φ} {fa fb : I}
    (hPa : P φa = π q fa) (hPb : P φb = π q fb) : P (φ - φa - φb) = π q (π q⁻¹ (P φ) - fa - fb) := by
  first
  | (aesop; done)
  | (simp; done)
  | omega
  | (norm_num; done)
  | positivity
  | decide
