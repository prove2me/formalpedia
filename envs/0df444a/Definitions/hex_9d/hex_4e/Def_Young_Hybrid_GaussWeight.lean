-- Prove2me | Definitions.hex_9d.hex_4e.Def_Young_Hybrid_GaussWeight
-- name    : Young_Hybrid_GaussWeight
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T15:44:59.266236+00:00
-- url     : https://prove2.me/theorems/9d4e5e5b-1e34-5992-95f8-a24ae4618d1f
-- title:
--   Young hybrid large sieve: GaussWeight definitions
-- statement:
--   Definitions for module `GaussWeight` of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358.
--
--   This bundle declares:
--
--   - `Young.Hybrid.gwC`: $c = exp((log 2)^2)$.
--   - `Young.Hybrid.lgw`: The weight $w(x) = c\cdot exp(-(log x)^2)$.
--   - `Young.Hybrid.gwM`: Its Mellin transform $w̃(s) = c\sqrt\pi \cdot exp(s^2/4)$.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/GaussWeight.lean

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Mathlib

/-!
# The Gaussian-log weight and its Mellin inversion (Theorem 1.5, stage A3)

`w(x) = c·exp(-(log x)²)` with `c = exp((log 2)²)`, so `w ≥ 1` on `[1/2, 1]` (`one_le_lgw`).
Its Mellin transform is `w̃(s) = c√π·exp(s²/4)`, with `|w̃(σ + it)| = c√π·exp((σ² - t²)/4)`
(`norm_gwM`), and Mellin inversion holds on every vertical line (`lgw_inversion`):
`w(y) = (1/2π) ∫ w̃(σ + it) y^{-(σ + it)} dt` for `y > 0`. The proof is a Gaussian integral
(`integral_kernel_exp`) after `y = e^v`. Summing over `n` with `Σ |a_n| n^{-σ} < ∞` gives
`Σ a_n w(n/X) = (1/2π) ∫ w̃(σ + it) X^{σ + it} Σ a_n n^{-(σ + it)} dt` (`lgw_sum_inversion`).
-/

open Complex MeasureTheory

namespace Young.Hybrid

/-- `c = exp((log 2)²)`. -/
noncomputable def gwC : ℝ := Real.exp (Real.log 2 ^ 2)

/-- The weight `w(x) = c·exp(-(log x)²)`. -/
noncomputable def lgw (x : ℝ) : ℝ := gwC * Real.exp (-(Real.log x ^ 2))

/-- Its Mellin transform `w̃(s) = c√π·exp(s²/4)`. -/
noncomputable def gwM (s : ℂ) : ℂ := gwC * Real.sqrt Real.pi * cexp (s ^ 2 / 4)



















end Young.Hybrid


