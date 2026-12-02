-- Prove2me | Definitions.hex_40.hex_94.Def_DeGiorgi_EllipticCoefficients
-- name    : DeGiorgi_EllipticCoefficients
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T15:36:23.686165+00:00
-- url     : https://prove2.me/theorems/40943adc-858d-546a-a1fb-701ad8bc09bc
-- title:
--   Elliptic Coefficients
-- statement:
--   Definitions and structural lemmas for Elliptic Coefficients, from Scott Armstrong and Julia Kempe (scottnarmstrong/DeGiorgi; see pinned Apache-2.0 LICENSE and README.md)'s pinned De Giorgi-Nash-Moser Hölder Regularity and Harnack Inequality for Elliptic PDEs development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/EllipticCoefficients.lean

import Definitions.hex_11.hex_84.Def_DeGiorgi_Foundations
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace DeGiorgi
abbrev AmbientSpace (d : ℕ) := EuclideanSpace ℝ (Fin d)
def matMulE {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (ξ : AmbientSpace d) : AmbientSpace d :=
  WithLp.toLp 2 (Matrix.mulVec M ξ.ofLp)
structure EllipticCoeff (d : ℕ) [NeZero d] (Ω : Set (AmbientSpace d)) where
  /-- Matrix-valued coefficient field. -/
  a : AmbientSpace d → Matrix (Fin d) (Fin d) ℝ
  /-- Lower ellipticity constant. -/
  lam : ℝ
  /-- Upper ellipticity constant. -/
  Λ : ℝ
  /-- Componentwise measurability of the coefficient field. -/
  measurable_comp : ∀ i j, Measurable (fun x => a x i j)
  /-- Positivity of the lower ellipticity constant. -/
  hlam : 0 < lam
  /-- Comparison of lower and upper ellipticity scales. -/
  hΛ : lam ≤ Λ
  /-- Coercivity on `a`, stated almost everywhere on `Ω`. -/
  coercive : ∀ᵐ x ∂(MeasureTheory.volume.restrict Ω), ∀ ξ : AmbientSpace d,
    lam * ‖ξ‖ ^ 2 ≤ ⟪ξ, matMulE (a x) ξ⟫_ℝ
  /-- Coercivity on `a⁻¹`, stated almost everywhere on `Ω`. -/
  coercive_inv : ∀ᵐ x ∂(MeasureTheory.volume.restrict Ω), ∀ ξ : AmbientSpace d,
    Λ⁻¹ * ‖ξ‖ ^ 2 ≤ ⟪ξ, matMulE ((a x)⁻¹) ξ⟫_ℝ
def ellipticityRatio {d : ℕ} [NeZero d] {Ω : Set (AmbientSpace d)}
    (A : EllipticCoeff d Ω) : ℝ :=
  A.Λ / A.lam
abbrev NormalizedEllipticCoeff (d : ℕ) [NeZero d] (Ω : Set (AmbientSpace d)) :=
  {A : EllipticCoeff d Ω // A.lam = 1}
namespace EllipticCoeff
variable {d : ℕ} [NeZero d] {Ω : Set (AmbientSpace d)} (A : EllipticCoeff d Ω)
end EllipticCoeff
namespace NormalizedEllipticCoeff
variable {d : ℕ} [NeZero d] {Ω : Set (AmbientSpace d)}
  (A : NormalizedEllipticCoeff d Ω)
end NormalizedEllipticCoeff
end DeGiorgi


