-- Prove2me | Definitions.hex_24.hex_2e.Def_Young_Hybrid_Delta2
-- name    : Young_Hybrid_Delta2
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:31:52.832216+00:00
-- url     : https://prove2.me/theorems/242ea91d-87dc-56d5-82d1-b11673b75ca5
-- title:
--   Young hybrid large sieve: Delta2 definitions
-- statement:
--   Definitions for module `Delta2` of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358.
--
--   This bundle declares:
--
--   - `Young.Hybrid.moduliAll`: The moduli $Q/2 < q \le  Q$, with no coprimality condition.
--   - `Young.Hybrid.lam1`: $\lambda _{\psi ,t}(a, b) = \psi (a) \bar{\psi (b)} (a/b)^{it}$ for a single character $\psi $.
--   - `Young.Hybrid.famG2`: The integrand of Young's $\Delta _2$ (5.8).
--   - `Young.Hybrid.youngSum2`: Young's quadratic form $\Delta _2$ (5.8).
--   - `Young.Hybrid.YoungBound2`: $\Delta _2(Q, k, T, N) \le  D$.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b9d9c892bce11f252b6192f50257446213319f31/Young/Young/Hybrid/Delta2.lean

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
import Definitions.hex_0d.hex_34.Def_Young_Hybrid_Reduction
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Mathlib

/-!
# Young's norm `Δ₂` (5.8)

`Δ₂(Q, k, T, N)` sums over all `Q/2 < q ≤ Q` (no condition `(q, k) = 1`) and the primitive
characters `ψ` mod `qk`:

`Δ₂ = max_{‖α‖ = 1} ∫_{T/2 ≤ |t| ≤ T} ∑_{Q/2 < q ≤ Q} ∑*_{ψ mod qk} |∑ α_{a,b} ψ(a) \bar ψ(b) (a/b)^{it}|² dt`.

For `(q, k) = 1` the map `(χ, θ) ↦ χθ` sends pairs of primitive characters mod `q` and mod `k`
injectively to primitive characters mod `qk`, so `Δ_prim ≤ Δ₂` (`youngBound_prim_of_two`).
With `Reduction.lean`, Theorem 1.6 for `Δ₂` is what Young's Section 5 proves.
-/

open Finset MeasureTheory

namespace Young.Hybrid

/-- The moduli `Q/2 < q ≤ Q`, with no coprimality condition. -/
noncomputable def moduliAll (Q : ℝ) : Finset ℕ :=
  (Icc 1 ⌊Q⌋₊).filter fun q ↦ Q / 2 < (q : ℝ)

/-- `λ_{ψ,t}(a, b) = ψ(a) \bar{ψ(b)} (a/b)^{it}` for a single character `ψ`. -/
noncomputable def lam1 {m : ℕ} (ψ : DirichletCharacter ℂ m) (t : ℝ) (p : ℕ × ℕ) : ℂ :=
  ψ p.1 * (starRingEnd ℂ) (ψ p.2) *
    Complex.exp ((t * (Real.log p.1 - Real.log p.2) : ℝ) * Complex.I)



open scoped Classical in
/-- The integrand of Young's `Δ₂` (5.8). -/
noncomputable def famG2 (Q : ℝ) (k : ℕ) (N : ℝ) (α : ℕ × ℕ → ℂ) (t : ℝ) : ℝ :=
  ∑ q ∈ moduliAll Q, ∑ ψ : DirichletCharacter ℂ (q * k) with ψ.IsPrimitive,
    ‖∑ p ∈ pairs N, α p * lam1 ψ t p‖ ^ 2

/-- Young's quadratic form `Δ₂` (5.8). -/
noncomputable def youngSum2 (Q : ℝ) (k : ℕ) (T N : ℝ) (α : ℕ × ℕ → ℂ) : ℝ :=
  ∫ t in dyadic T, famG2 Q k N α t

/-- `Δ₂(Q, k, T, N) ≤ D`. -/
def YoungBound2 (Q : ℝ) (k : ℕ) (T N D : ℝ) : Prop :=
  ∀ α : ℕ × ℕ → ℂ, youngSum2 Q k T N α ≤ D * ∑ p ∈ pairs N, ‖α p‖ ^ 2













end Young.Hybrid


