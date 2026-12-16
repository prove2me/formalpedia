-- Prove2me | Definitions.hex_04.hex_a9.Def_NewTensor_Defs
-- name    : NewTensor_Defs
-- status  : Definition
-- author  : @LG
-- created : 2026-12-16T16:59:35.943359+00:00
-- url     : https://prove2.me/theorems/04a9cb83-c513-503d-9ffe-83df089f2dca
-- title:
--   G and Christoffel symbols of the first kind (coordinate level)
-- statement:
--   Coordinate-level definitions for Problem #003: partialG (the coordinate partial derivative of a matrix field via fderiv along a basis vector), G_{alpha beta gamma} = partial_alpha g_{beta gamma} - partial_beta g_{alpha gamma}, and the Christoffel symbol of the first kind Gamma_{alpha beta gamma} = 1/2 (partial_beta g_{alpha gamma} + partial_gamma g_{alpha beta} - partial_alpha g_{beta gamma}). The metric is a smooth symmetric matrix field.
-- source:
--   https://assumptionsofphysics.org/problems/003-NewTensor

import Mathlib

namespace NewTensor

open Matrix

/-- The partial derivative ∂_α g_{βγ} of a matrix field g at x, in the α-th coordinate direction. -/
noncomputable def partialG (n : ℕ) (g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (α β γ : Fin n) (x : Fin n → ℝ) : ℝ :=
  fderiv ℝ (fun y => g y β γ) x (Pi.single α 1)

/-- G_{αβγ} = ∂_α g_{βγ} − ∂_β g_{αγ}. -/
noncomputable def G (n : ℕ) (g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (α β γ : Fin n) (x : Fin n → ℝ) : ℝ :=
  partialG n g α β γ x - partialG n g β α γ x

/-- Christoffel symbol of the first kind: Γ_{αβγ} = ½(∂_β g_{αγ} + ∂_γ g_{αβ} − ∂_α g_{βγ}). -/
noncomputable def christoffelFirst (n : ℕ) (g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (α β γ : Fin n) (x : Fin n → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (partialG n g β α γ x + partialG n g γ α β x - partialG n g α β γ x)

end NewTensor


