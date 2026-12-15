-- Prove2me | Definitions.hex_0d.hex_34.Def_Young_Hybrid_Reduction
-- name    : Young_Hybrid_Reduction
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:30:52.852094+00:00
-- url     : https://prove2.me/theorems/0d34ac55-386c-5ed4-86bc-143a457fa813
-- title:
--   Young hybrid large sieve: Reduction definitions
-- statement:
--   Definitions for module `Reduction` of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358.
--
--   This bundle declares:
--
--   - `Young.Hybrid.liftChar`: $\psi $ mod $j$ lifted to level $k$ (and $1$ if $j \nmid  k$).
--   - `Young.Hybrid.coprimeCoeff`: The coefficients restricted to $(ab, k) = 1$.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b9d9c892bce11f252b6192f50257446213319f31/Young/Young/Hybrid/Reduction.lean

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_d3.hex_d8.Def_Young_Hybrid_Bootstrap
import Definitions.hex_f6.hex_9b.Def_Young_Hybrid_Characters
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_36.hex_b3.Def_Young_Hybrid_Duality
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_12.hex_13.Def_Young_Hybrid_MonoN
import Definitions.hex_a5.hex_02.Def_Young_Hybrid_MonoQ
import Definitions.hex_e3.hex_27.Def_Young_Hybrid_Norm
import Definitions.hex_0f.hex_e8.Def_Young_Hybrid_PrimeBlock
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Mathlib

/-!
# From primitive `θ` to all `θ`

Young's Section 5 proves Theorems 1.5 and 1.6 for the norm `Δ_prim` (his (5.7)), where `θ` runs
over the primitive characters mod `k` only. Every `θ` mod `k` is induced by a unique primitive
`θ*` mod some `j ∣ k`, and `λ_{χθ,t}(a, b) = λ_{χθ*,t}(a, b)` when `(ab, k) = 1` and `0` otherwise.
Hence (`youngBound_all_of_prim`)

`Δ(Q, k, T, N) ≤ ∑_{j ∣ k} Δ_prim(Q, j, T, N)`,

and with the divisor bound every bound `H1(e)`, `H2(e)` for `Δ_prim` transfers to `Δ`
(`h1_all_of_prim`, `h2_all_of_prim`). So Theorems 1.5 and 1.6 for `Δ_prim` give Theorem 1.1
(`theorem11_of_prim`).
-/

open Finset MeasureTheory Real

namespace Young.Hybrid

/-- `ψ` mod `j` lifted to level `k` (and `1` if `j ∤ k`). -/
noncomputable def liftChar (k : ℕ) (x : Σ j : ℕ, DirichletCharacter ℂ j) :
    DirichletCharacter ℂ k :=
  if h : x.1 ∣ k then DirichletCharacter.changeLevel h x.2 else 1



/-- The coefficients restricted to `(ab, k) = 1`. -/
noncomputable def coprimeCoeff (k : ℕ) (α : ℕ × ℕ → ℂ) (x : ℕ × ℕ) : ℂ := by
  classical
  exact if Nat.Coprime (x.1 * x.2) k then α x else 0













/-! ### Transferring `H1` and `H2` -/









end Young.Hybrid


