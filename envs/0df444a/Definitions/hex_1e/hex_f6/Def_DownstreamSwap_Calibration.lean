-- Prove2me | Definitions.hex_1e.hex_f6.Def_DownstreamSwap_Calibration
-- name    : DownstreamSwap_Calibration
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T21:24:50.50648+00:00
-- url     : https://prove2.me/theorems/1ef685e6-819c-5624-ae99-99d075492faa
-- title:
--   Recalibrated predictions, $\ell_1$-calibration error ECE and squared $\ell_2$ calibration error $K_2$
-- statement:
--   Definition 7 (p. 16). For a transcript $\pi_T=((\hat y_t,y_t))_t$:
--
--   1. $n(\hat y)=|\{t:\hat y_t=\hat y\}|$ and the recalibrated prediction $\sigma(\hat y)=\frac{1}{n(\hat y)}\sum_{t:\hat y_t=\hat y}y_t$.
--   2. $\mathrm{ECE}(\pi_T)=\sum_{t=1}^T\|\hat y_t-\sigma(\hat y_t)\|_1$.
--   3. $K_2(\pi_T)=\sum_{t=1}^T\|\hat y_t-\sigma(\hat y_t)\|_2^2$.
--
--   **Formalization Note** The $\ell_1$ norm and squared $\ell_2$ norm are written as coordinate sums; these are the right-hand forms of Definition 7, equal to the $n(\hat y)$-weighted sums over predicted values. $\sigma$ is only evaluated at predicted values, where $n\ge1$. The simplex $\Delta_d$ of Section 4 is Mathlib's `stdSimplex ℝ (Fin d)`.
-- source:
--   Rivkin et al., Improved Multi-Dimensional Forecasting for Swap Regret, arXiv:2606.29533v1, Definition 7, p. 16

import Mathlib

namespace DownstreamSwap

/-!
# ℓ1 and squared ℓ2 calibration error of a transcript

Rivkin, Deo-Campo Vuong, Kleinberg, Onyeze, Sinanaj and Tardos, *Improved Multi-Dimensional
Forecasting for Swap Regret*, arXiv:2606.29533v1, Definition 7 (p. 16). Printed page = PDF page.

**Formalization Note.**
* A transcript is `π : Fin T → (Fin d → ℝ) × (Fin d → ℝ)`, entry `t` = `(ŷ_t, y_t)`.
* `predCount π z = n(z) = |{t : ŷ_t = z}|` and `recal π z = σ(z) = (∑_{t : ŷ_t = z} y_t) / n(z)`.
  Both are used only at predicted values `z = ŷ_t`, where `n(z) ≥ 1`, so the division is never
  by zero there.
* `ece π = ∑_t ‖ŷ_t − σ(ŷ_t)‖_1` and `k2 π = ∑_t ‖ŷ_t − σ(ŷ_t)‖_2²`, with the `ℓ1` norm and the
  squared `ℓ2` norm written as coordinate sums (Mathlib's norm on `Fin d → ℝ` is the sup norm).
  These are the right-hand forms of Definition 7; the left-hand forms (sums over `ŷ ∈ P`
  weighted by `n(ŷ)`) are equal to them.
* The probability simplex `Δ_d = {y ∈ ℝ^d_{≥0} | ∑_i y_i = 1}` of Lemma 8 is Mathlib's
  `stdSimplex ℝ (Fin d)`.
-/

open Classical

/-- `n(z) = |{t ∈ [T] : ŷ_t = z}|` (Definition 7, p. 16). -/
noncomputable def predCount {d T : ℕ} (π : Fin T → (Fin d → ℝ) × (Fin d → ℝ))
    (z : Fin d → ℝ) : ℕ :=
  (Finset.univ.filter (fun t => (π t).1 = z)).card

/-- The recalibrated prediction `σ(z) = (∑_{t : ŷ_t = z} y_t) / n(z)` (Definition 7, p. 16). -/
noncomputable def recal {d T : ℕ} (π : Fin T → (Fin d → ℝ) × (Fin d → ℝ))
    (z : Fin d → ℝ) : Fin d → ℝ :=
  ((predCount π z : ℝ))⁻¹ • ∑ t ∈ Finset.univ.filter (fun t => (π t).1 = z), (π t).2

/-- The `ℓ1`-calibration error `ECE(π_T) = ∑_t ‖ŷ_t − σ(ŷ_t)‖_1` (Definition 7, p. 16). -/
noncomputable def ece {d T : ℕ} (π : Fin T → (Fin d → ℝ) × (Fin d → ℝ)) : ℝ :=
  ∑ t, ∑ i, |(π t).1 i - recal π (π t).1 i|

/-- The squared `ℓ2` bias `K2(π_T) = ∑_t ‖ŷ_t − σ(ŷ_t)‖_2²` (Definition 7, p. 16). -/
noncomputable def k2 {d T : ℕ} (π : Fin T → (Fin d → ℝ) × (Fin d → ℝ)) : ℝ :=
  ∑ t, ∑ i, ((π t).1 i - recal π (π t).1 i) ^ 2

end DownstreamSwap


