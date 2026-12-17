-- Prove2me | Definitions.hex_31.hex_e1.Def_Young_Hybrid_FEPair
-- name    : Young_Hybrid_FEPair
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:04:34.434061+00:00
-- url     : https://prove2.me/theorems/31e1461c-9895-535d-9be7-8a2707c95de4
-- title:
--   Young hybrid large sieve: FEPair definitions
-- statement:
--   Definitions for module `FEPair` of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358.
--
--   This bundle declares:
--
--   - `Young.Hybrid.pairCoef`: The coefficient $\chi (m) \bar \chi (n) (m/n)^{iu}$ at $(m, n) = (i.1 + 1, i.2 + 1)$.
--   - `Young.Hybrid.pairKernel`: The pair kernel $K_\chi (u)$.
--   - `Young.Hybrid.eulerFac`: The Euler factor $E(w) = \prod _{p | M} (1 - \chi *(p) p^{-w})$ relating $L(w, \chi )$ and $L(w, \chi *)$.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/FEPair.lean

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_64.hex_88.Def_Young_Hybrid_ElemMellin
import Definitions.hex_eb.hex_58.Def_Young_Hybrid_GammaFactor
import Definitions.hex_62.hex_ba.Def_Young_Hybrid_GammaRatio
import Definitions.hex_9d.hex_4e.Def_Young_Hybrid_GaussWeight
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_e5.hex_2e.Def_Young_Hybrid_LFunGrowth
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Mathlib

/-!
# The pair kernel and its Mellin form (Theorem 1.5, stage E)

For a Dirichlet character `χ` mod `M`, `u ∈ ℝ` and `N > 0`, the *pair kernel* is
`K_χ(u) = Σ_{m,n ≥ 1} w(mn/N) χ(m) \bar χ(n) (m/n)^{iu}`.
After opening the square in `S_∞`, each pair of family members contributes `K_ξ(t₂ - t₁)` with
`ξ = \bar ψ₁ ψ₂`. Mellin inversion gives (`pairKernel_mellin`)
`K_χ(u) = (1/2π) ∫ w̃(2 + it) N^{2+it} L(2 + it - iu, χ) L(2 + it + iu, χ⁻¹) dt`.
-/

open Complex MeasureTheory

namespace Young.Hybrid





/-- The coefficient `χ(m) \bar χ(n) (m/n)^{iu}` at `(m, n) = (i.1 + 1, i.2 + 1)`. -/
noncomputable def pairCoef {M : ℕ} (χ : DirichletCharacter ℂ M) (u : ℝ) (i : ℕ × ℕ) : ℂ :=
  χ ((i.1 + 1 : ℕ) : ZMod M) * ((i.1 + 1 : ℕ) : ℂ) ^ ((u : ℂ) * I) *
    (χ⁻¹ ((i.2 + 1 : ℕ) : ZMod M) * ((i.2 + 1 : ℕ) : ℂ) ^ (-((u : ℂ) * I)))



/-- The pair kernel `K_χ(u)`. -/
noncomputable def pairKernel {M : ℕ} (χ : DirichletCharacter ℂ M) (u N : ℝ) : ℂ :=
  ∑' i : ℕ × ℕ, pairCoef χ u i * (lgw ((((i.1 + 1 : ℕ) : ℝ) * ((i.2 + 1 : ℕ) : ℝ)) / N) : ℂ)





/-! ### Shifting to `Re s = -ε` off the diagonal -/





/-! ### The functional equation on `Re s = -ε` -/

/-- The Euler factor `E(w) = ∏_{p | M} (1 - χ*(p) p^{-w})` relating `L(w, χ)` and `L(w, χ*)`. -/
noncomputable def eulerFac {q : ℕ} (M : ℕ) (χs : DirichletCharacter ℂ q) (w : ℂ) : ℂ :=
  ∏ p ∈ M.primeFactors, (1 - χs p * (p : ℂ) ^ (-w))





end Young.Hybrid


