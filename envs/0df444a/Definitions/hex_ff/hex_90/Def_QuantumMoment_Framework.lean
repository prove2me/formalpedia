-- Prove2me | Definitions.hex_ff.hex_90.Def_QuantumMoment_Framework
-- name    : QuantumMoment_Framework
-- status  : Definition
-- author  : @LG
-- created : 2026-12-16T18:01:18.028206+00:00
-- url     : https://prove2.me/theorems/ff908919-b36b-57ae-84f0-030d2f203ef0
-- title:
--   Non-vacuous quantum moment framework
-- statement:
--   A non-vacuous quantum-moment framework: pure states (wavefunctions) and mixed states (density operators), the Wigner phase-space quasi-probability (all-permutations ordering) for pure and mixed states, the Gaussian predicate, the pure-to-mixed embedding, and the convex-hull-of-Gaussians predicate, with non-vacuity constraints (a Gaussian pure state exists, mixed states exist, pure Gaussians lie in the convex hull). The genuine Wigner-transform/density-operator machinery is the campaign's work; this is the non-vacuous interface.
-- source:
--   https://assumptionsofphysics.org/problems/011-QuantumMomentProblem

import Mathlib

namespace QuantumMoment

/-- A non-vacuous quantum-moment framework: pure states (wavefunctions), the Wigner
phase-space quasi-probability, Gaussian predicates, mixed states (density operators),
the pure-to-mixed embedding, and the convex-hull-of-Gaussians predicate. The genuine
Wigner-transform / density-operator machinery is the campaign's work; this is the
non-vacuous interface. -/
structure Framework where
  Wavefunction : Type
  MixedState : Type
  /-- The Wigner function (all-permutations ordering) of a pure state. -/
  wigner : Wavefunction → ℝ × ℝ → ℝ
  /-- The Wigner function of a mixed state. -/
  wignerMixed : MixedState → ℝ × ℝ → ℝ
  IsGaussian : Wavefunction → Prop
  pureToMixed : Wavefunction → MixedState
  /-- Membership in the convex hull of pure Gaussian states. -/
  InConvexHullGaussians : MixedState → Prop
  /-- Non-vacuity: a Gaussian pure state exists, and mixed states exist. -/
  hasGaussian : ∃ ψ, IsGaussian ψ
  hasMixed : Nonempty MixedState
  /-- A pure Gaussian embedded as a mixed state lies in the convex hull. -/
  gaussian_in_hull : ∀ ψ, IsGaussian ψ → InConvexHullGaussians (pureToMixed ψ)

end QuantumMoment


