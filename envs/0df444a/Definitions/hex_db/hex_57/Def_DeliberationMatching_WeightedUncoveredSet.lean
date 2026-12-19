-- Prove2me | Definitions.hex_db.hex_57.Def_DeliberationMatching_WeightedUncoveredSet
-- name    : DeliberationMatching_WeightedUncoveredSet
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-18T17:29:19.125258+00:00
-- url     : https://prove2.me/theorems/db5757b1-6a6c-562e-a2c0-362aeb29039f
-- title:
--   The $\lambda$-weighted uncovered set $\mathrm{WUS}_\lambda$ of a weighted tournament
-- statement:
--   For a weighted tournament $f:C\times C\to\mathbb R$ and $\lambda\in\mathbb R$, a candidate $\Psi$ is in $\mathrm{WUS}_\lambda$ if for every other candidate $\Upsilon$ either $f(\Psi\Upsilon)\ge1-\lambda$, or there is a third candidate $\Delta$ ($\Delta\ne\Psi,\Upsilon$) with $f(\Psi\Delta)\ge1-\lambda$ and $f(\Delta\Upsilon)\ge\lambda$.
--
--   **Formalization Note** For $\lambda\ge1/2$ and $f(\Psi\Upsilon)+f(\Upsilon\Psi)=1$ this coincides with allowing $\Delta\in\{\Psi,\Upsilon\}$, since those choices imply the first clause.
-- source:
--   Munagala, Ye, Zhang, Deliberation via Matching, arXiv:2511.00986v2, Section 2, p. 6 (PDF 8)

import Mathlib

set_option autoImplicit false

namespace DeliberationMatching

/-- The **`λ`-weighted uncovered set** `WUS_λ` of a weighted tournament `f : C → C → ℝ`
(`f Ψ Υ` is the weight of the edge `Ψ → Υ`): `Ψ ∈ WUS_λ` iff for every other candidate `Υ`,
either `f(ΨΥ) ≥ 1 − λ`, or there is a third candidate `Δ` with `f(ΨΔ) ≥ 1 − λ` and
`f(ΔΥ) ≥ λ`.

arXiv:2511.00986v2, Section 2, p. 6 (PDF 8): "a candidate Ψ is in the λ-weighted uncovered set
WUS_λ if for every other candidate Υ, either 1. f(ΨΥ) ⩾ 1 − λ, or 2. there exists a third
candidate Δ such that f(ΨΔ) ⩾ 1 − λ and f(ΔΥ) ⩾ λ."

**Formalization Note.** "Third" is read as `Δ ≠ Ψ` and `Δ ≠ Υ`. For `λ ≥ 1/2` and a
tournament with `f(ΨΥ) + f(ΥΨ) = 1` this is the same set as allowing any `Δ`. -/
def WUS {C : Type} (lam : ℝ) (f : C → C → ℝ) : Set C :=
  {Ψ | ∀ Υ, Υ ≠ Ψ →
    1 - lam ≤ f Ψ Υ ∨ ∃ Δ, Δ ≠ Ψ ∧ Δ ≠ Υ ∧ 1 - lam ≤ f Ψ Δ ∧ lam ≤ f Δ Υ}

end DeliberationMatching


