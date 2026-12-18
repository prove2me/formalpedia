-- Prove2me | Definitions.hex_4d.hex_c8.Def_CoupledMinMaxHardness_LinVI
-- name    : CoupledMinMaxHardness_LinVI
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:09:43.013507+00:00
-- url     : https://prove2.me/theorems/4dc8c11f-7ef5-5e84-9cdf-3e181659f996
-- title:
--   Problem 10 — LinVI solutions and their single-component-deviation version
-- statement:
--   For $D\in\mathbb R^{d\times d}$, $c\in\mathbb R^d$ and $\epsilon$: $z$ **solves LinVI** (Problem 10, p. 13) if $z\in[0,1]^d$ and $(Dz+c)^\top(z'-z)\ge-\epsilon$ for all $z'\in[0,1]^d$; $z$ solves it **against single-component deviations** (Theorem 3.4, p. 15) if $z\in[0,1]^d$ and $(Dz+c)_i(z'_i-z_i)\ge-\epsilon$ for all $i\in[d]$ and $z'_i\in[0,1]$.
-- source:
--   arXiv:2411.03248v3, Problem 10, p. 13; Theorem 3.4, p. 15

import Mathlib
import Definitions.hex_1b.hex_c3.Def_CoupledMinMaxHardness_Geometry

set_option autoImplicit false

open scoped Matrix

namespace CoupledMinMaxHardness

/-- A **solution of LinVI** with approximation `ϵ` (Bernasconi, Castiglioni, Celli and Farina,
arXiv:2411.03248v3, Problem 10, p. 13): `z ∈ [0,1]^d` with `(Dz + c)ᵀ(z′ − z) ≥ −ϵ` for all
`z′ ∈ [0,1]^d`. -/
def IsLinVISol {d : ℕ} (D : Matrix (Fin d) (Fin d) ℝ) (c : Fin d → ℝ) (ε : ℝ)
    (z : Fin d → ℝ) : Prop :=
  z ∈ cube d ∧ ∀ z' ∈ cube d, dot (D *ᵥ z + c) (z' - z) ≥ -ε

/-- A **solution of LinVI against single-component deviations** (Theorem 3.4, p. 15):
`z ∈ [0,1]^d` with `(Dz + c)ᵢ · (z′ᵢ − zᵢ) ≥ −ϵ` for all `i ∈ [d]` and `z′ᵢ ∈ [0, 1]`. -/
def IsLinVICoordSol {d : ℕ} (D : Matrix (Fin d) (Fin d) ℝ) (c : Fin d → ℝ) (ε : ℝ)
    (z : Fin d → ℝ) : Prop :=
  z ∈ cube d ∧ ∀ i, ∀ t ∈ Set.Icc (0 : ℝ) 1, (D *ᵥ z + c) i * (t - z i) ≥ -ε

end CoupledMinMaxHardness


