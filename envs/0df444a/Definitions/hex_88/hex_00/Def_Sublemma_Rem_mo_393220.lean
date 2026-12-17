-- Prove2me | Definitions.hex_88.hex_00.Def_Sublemma_Rem_mo_393220
-- name    : Sublemma_Rem_mo_393220
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T01:24:12.173213+00:00
-- url     : https://prove2.me/theorems/88007251-3d60-5f8d-90f0-aaa46a5bded8
-- title:
--   Helpers for mo:393220
-- statement:
--   Lean definitions for Sublemma.MO.mo_393220.
--
--   Source: https://mathoverflow.net/questions/393220
-- source:
--   https://mathoverflow.net/questions/393220

import Mathlib

set_option autoImplicit false

namespace Problem

open MeasureTheory Filter Set
open scoped ENNReal

/-- The weighted Dirichlet energy of a square root is extended by relaxation.
Normalized squares converging a.e. to a probability density converge in L¹.
Testing every approximating sequence bounds entropy by the relaxed energy. -/
def weightedLSI {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] (μ : Measure E) (B : E → E ≃L[ℝ] E)
    (β : ℝ) : Prop :=
  ∀ h : E → ℝ, Measurable h → (∀ x, 0 ≤ h x) → Integrable h μ →
    (∫ x, h x ∂μ) = 1 →
    ∀ f : ℕ → E → ℝ, (∀ n, ContDiff ℝ 1 (f n)) → (∀ n, HasCompactSupport (f n)) →
    (∀ n, (∫ x, f n x ^ 2 ∂μ) = 1) →
    (∀ᵐ x ∂μ, Tendsto (fun n => f n x ^ 2) atTop (nhds (h x))) →
    (∫⁻ x, ENNReal.ofReal (InformationTheory.klFun (h x)) ∂μ) ≤
      liminf (fun n => ENNReal.ofReal (2/β) *
        ∫⁻ x, ENNReal.ofReal (‖B x (gradient (f n) x)‖ ^ 2) ∂μ) atTop

/-- Use the metric at the first coordinate of a coupling. -/
noncomputable def cost {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] (B : E → E ≃L[ℝ] E) (ρ μ : Measure E) : ℝ≥0∞ :=
  ⨅ (γ : Measure (E × E)) (_ : γ.map Prod.fst = ρ) (_ : γ.map Prod.snd = μ),
    ∫⁻ z, ENNReal.ofReal (‖(B z.1).symm (z.1-z.2)‖ ^ 2) ∂γ

end Problem


