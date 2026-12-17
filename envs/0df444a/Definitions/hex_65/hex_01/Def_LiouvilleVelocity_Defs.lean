-- Prove2me | Definitions.hex_65.hex_01.Def_LiouvilleVelocity_Defs
-- name    : LiouvilleVelocity_Defs
-- status  : Definition
-- author  : @LG
-- created : 2026-12-17T18:21:06.588508+00:00
-- url     : https://prove2.me/theorems/6501b3bb-0a83-5932-98ec-b0351e04958a
-- title:
--   Liouville in velocity variables: setup and state measure
-- statement:
--   A setup for Liouville's theorem in position-velocity variables: the Legendre transform Λ (x,v)↦(x,p(x,v)) with inverse, the canonical Hamiltonian flow preserving Lebesgue measure (canonical Liouville as hypothesis), and the Jacobian J=det DΛ=det(∂p/∂v) (non-degenerate, measurable). Defines velocityMeasure (|J| dx dv, the conserved state count) and velocityFlow (the canonical flow conjugated by Λ).
-- source:
--   https://assumptionsofphysics.org/problems/018-LiouvilleInVelocity

import Mathlib

namespace LiouvilleVelocity

open MeasureTheory

/-- The position–velocity state space (x, v) in dimension n. -/
abbrev State (n : ℕ) := (Fin n → ℝ) × (Fin n → ℝ)

/-- A Liouville-in-velocity setup: the Legendre transform to canonical (x,p) coordinates,
the canonical Hamiltonian flow (which preserves Lebesgue measure — canonical Liouville),
and the Jacobian determinant of the Legendre transform. -/
structure Setup where
  n : ℕ
  /-- Legendre transform (x, v) ↦ (x, p(x,v)). -/
  Λ : State n → State n
  /-- Inverse Legendre transform. -/
  Λinv : State n → State n
  left_inv : Function.LeftInverse Λinv Λ
  right_inv : Function.RightInverse Λinv Λ
  /-- The canonical Hamiltonian flow in (x, p). -/
  canonicalFlow : ℝ → State n → State n
  /-- Canonical Liouville: the canonical flow preserves Lebesgue measure. -/
  canonical_liouville : ∀ t, MeasurePreserving (canonicalFlow t) volume volume
  /-- Jacobian determinant of the Legendre transform, det(∂p/∂v). -/
  jacobian : State n → ℝ
  jacobian_correct : ∀ s, jacobian s = (fderiv ℝ Λ s).det
  nondeg : ∀ s, jacobian s ≠ 0
  jacobian_measurable : Measurable jacobian
  flow_measurable : ∀ t, Measurable (Λinv ∘ canonicalFlow t ∘ Λ)

/-- The velocity-space state measure: |det(∂p/∂v)| dx dv (the conserved state count). -/
noncomputable def velocityMeasure (S : Setup) : Measure (State S.n) :=
  volume.withDensity (fun s => ENNReal.ofReal |S.jacobian s|)

/-- The (x, v) flow: the canonical flow conjugated by the Legendre transform. -/
noncomputable def velocityFlow (S : Setup) (t : ℝ) : State S.n → State S.n :=
  S.Λinv ∘ S.canonicalFlow t ∘ S.Λ

end LiouvilleVelocity


