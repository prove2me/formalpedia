-- Prove2me | Definitions.hex_8b.hex_34.Def_Young_Hybrid_ShiftT
-- name    : Young_Hybrid_ShiftT
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:28:03.421995+00:00
-- url     : https://prove2.me/theorems/8b342140-3d89-5ba3-a922-2592da6742b0
-- title:
--   Young hybrid large sieve: ShiftT definitions
-- statement:
--   Definitions for module `ShiftT` of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358.
--
--   This bundle declares:
--
--   - `Young.Hybrid.eitPair`: $(a/b)^{ic} = e^{ic(log a - log b)}$.
--   - `Young.Hybrid.shiftCoeff`: The coefficients twisted by $(a/b)^{ic}$.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b9d9c892bce11f252b6192f50257446213319f31/Young/Young/Hybrid/ShiftT.lean

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_12.hex_13.Def_Young_Hybrid_MonoN
import Definitions.hex_e3.hex_27.Def_Young_Hybrid_Norm
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Mathlib

/-!
# Lemma T: shifting the height `t`

Translating `t ↦ t + c` multiplies `λ_{χθ,t}(a, b)` by the unimodular `(a/b)^{ic}`, which can be
moved into the coefficients (`famG_add`). Covering `T/2 ≤ |t| ≤ T` by `≤ 2(T/T' + 1)`
translates of `[T'/2, T']` gives

`youngBound_shift_T`: if `Δ_Θ(Q, k, T', N) ≤ D` and `0 < T' ≤ T`, then
`Δ_Θ(Q, k, T, N) ≤ 4 (T/T') D`.

The blueprint uses this to bound `X_eff Δ(R, ℓ, U, M)` with `X_eff < 1` (main-term section, bound
on `S⁽⁰⁾_{∞,2}`) and to move `|τ| ≤ 1` to height `≥ 1`.
-/

open Finset MeasureTheory

namespace Young.Hybrid

/-- `(a/b)^{ic} = e^{ic(log a − log b)}`. -/
noncomputable def eitPair (c : ℝ) (x : ℕ × ℕ) : ℂ :=
  Complex.exp ((c * (Real.log x.1 - Real.log x.2) : ℝ) * Complex.I)



/-- The coefficients twisted by `(a/b)^{ic}`. -/
noncomputable def shiftCoeff (c : ℝ) (γ : ℕ × ℕ → ℂ) (x : ℕ × ℕ) : ℂ := γ x * eitPair c x







variable {Θ : ThetaSel}









end Young.Hybrid


