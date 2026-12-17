-- Prove2me | Definitions.hex_f0.hex_98.Def_Sublemma_Rem_mo_383425
-- name    : Sublemma_Rem_mo_383425
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T01:24:24.395106+00:00
-- url     : https://prove2.me/theorems/f098c6c7-49fc-5f4c-bfbc-279d3aefaee9
-- title:
--   Helpers for mo:383425
-- statement:
--   Lean definitions for MathOverflow 383425: Restricted Perron-Bremermann envelopes.
--
--   Source: https://mathoverflow.net/questions/383425
-- source:
--   https://mathoverflow.net/questions/383425

import Mathlib

set_option autoImplicit false

namespace Problem

open MeasureTheory

/-- Complex Euclidean space `ℂ^n`. -/
abbrev E (n : ℕ) := EuclideanSpace ℂ (Fin n)

/-- Strictly pseudoconvex domain in `ℂ^n`: bounded, open, connected, `C²` defining function
with nonvanishing gradient on the boundary and positive definite Levi form on the complex
tangent space at boundary points. -/
def IsStrictlyPseudoconvexDomain {n : ℕ} (Ω : Set (E n)) : Prop :=
  IsOpen Ω ∧ IsConnected Ω ∧ Bornology.IsBounded Ω ∧
    ∃ ρ : E n → ℝ, ContDiff ℝ 2 ρ ∧ Ω = {z | ρ z < 0} ∧
      (∀ z ∈ frontier Ω, fderiv ℝ ρ z ≠ 0) ∧
      ∀ z ∈ frontier Ω, ∀ w : E n, w ≠ 0 →
        fderiv ℝ ρ z w = 0 → fderiv ℝ ρ z (Complex.I • w) = 0 →
          0 < iteratedFDeriv ℝ 2 ρ z ![w, w] + iteratedFDeriv ℝ 2 ρ z ![Complex.I • w, Complex.I • w]

/-- Mean over the unit circle `(1/2π) ∫_0^{2π} f(θ) dθ` of an `EReal`-valued function,
as (mean of positive part) − (mean of negative part). -/
noncomputable def circleMean (f : ℝ → EReal) : EReal :=
  (((∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), (max (f θ) 0).toENNReal) /
      ENNReal.ofReal (2 * Real.pi) : ENNReal) : EReal) -
  (((∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), (max (-f θ) 0).toENNReal) /
      ENNReal.ofReal (2 * Real.pi) : ENNReal) : EReal)

/-- Plurisubharmonic functions on `Ω ⊆ ℂ^n` (values in `[-∞, ∞)`). -/
def IsPSH {n : ℕ} (Ω : Set (E n)) (u : E n → EReal) : Prop :=
  (∀ z ∈ Ω, u z ≠ ⊤) ∧ UpperSemicontinuousOn u Ω ∧
    ∀ z ∈ Ω, ∀ w : E n, (∀ t : ℂ, ‖t‖ ≤ 1 → z + t • w ∈ Ω) →
      u z ≤ circleMean (fun θ : ℝ => u (z + Complex.exp ((θ : ℂ) * Complex.I) • w))

/-- The restricted envelope `V(z) = sup { u(z) : u ∈ PSH(Ω), u ≤ φ, sup_Ω u < +∞ }`. -/
noncomputable def V {n : ℕ} (Ω : Set (E n)) (φ : E n → EReal) (z : E n) : EReal :=
  sSup {x : EReal | ∃ u : E n → EReal, IsPSH Ω u ∧ (∀ y ∈ Ω, u y ≤ φ y) ∧
    (∃ M : ℝ, ∀ y ∈ Ω, u y ≤ (M : EReal)) ∧ x = u z}

end Problem


