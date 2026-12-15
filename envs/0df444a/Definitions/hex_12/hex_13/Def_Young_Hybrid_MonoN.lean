-- Prove2me | Definitions.hex_12.hex_13.Def_Young_Hybrid_MonoN
-- name    : Young_Hybrid_MonoN
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:27:29.111085+00:00
-- url     : https://prove2.me/theorems/1213f5ab-73f8-5201-981b-5e928110934b
-- title:
--   Young hybrid large sieve: MonoN definitions
-- statement:
--   Definitions for module `MonoN` of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358.
--
--   This bundle declares:
--
--   - `Young.Hybrid.liftCoeff`: The coefficients $\delta (A, b) = \gamma (A/p, b)$ on the pairs of size $Np$ coming from pairs $(a, b)$ of size $N$ with $p \nmid  ab$.
--   - `Young.Hybrid.famG`: The integrand of $youngSum$.
--   - `Young.Hybrid.divCoeff`: The coefficients restricted to $p \mid  ab$.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b9d9c892bce11f252b6192f50257446213319f31/Young/Young/Hybrid/MonoN.lean

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_e3.hex_27.Def_Young_Hybrid_Norm
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Mathlib

/-!
# Monotonicity of `Δ` in `N` (Young's Lemma 2.1)

If `Ps` is a set of primes `p ≥ P`, none dividing `k`, with `|Ps| log P ≥ 2 (log Q + 2 log N)`, and
`Δ(Q, k, T, Np) ≤ D` for every `p ∈ Ps`, then `Δ(Q, k, T, N) ≤ 4D` (`youngBound_of_mul_prime`).

The proof is Young's (after Forti–Viola and Heath-Brown): average over `p ∈ Ps`; the moduli `q`
divisible by `p` and the pairs with `p ∣ ab` are rare and cost at most `Δ(Q, k, T, N)/2`; for the
others, `(a, b) ↦ (pa, b)` maps the pairs of size `N` to pairs of size `Np`, and
`λ(pa, b) = ψ(p) p^{it} λ(a, b)` with `|ψ(p) p^{it}| = 1`.
-/

open Finset MeasureTheory

namespace Young.Hybrid

/-! ### Counting prime divisors -/



/-! ### Multiplying `a` by a prime -/







/-- The coefficients `δ(A, b) = γ(A/p, b)` on the pairs of size `Np` coming from pairs `(a, b)`
of size `N` with `p ∤ ab`. -/
noncomputable def liftCoeff (N : ℝ) (p : ℕ) (γ : ℕ × ℕ → ℂ) (y : ℕ × ℕ) : ℂ := by
  classical
  exact if p ∣ y.1 ∧ (y.1 / p, y.2) ∈ pairs N ∧ ¬ p ∣ y.1 / p * y.2 then γ (y.1 / p, y.2) else 0









/-! ### The argument -/

open scoped Classical in
/-- The integrand of `youngSum`. -/
noncomputable def famG (Θ : ThetaSel) (Q : ℝ) (k : ℕ) (N : ℝ) (γ : ℕ × ℕ → ℂ) (t : ℝ) : ℝ :=
  ∑ q ∈ moduli Q k, ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive,
    ∑ θ : DirichletCharacter ℂ k, ‖∑ x ∈ pairs N, γ x * lamΘ Θ χ θ t x‖ ^ 2

variable {Θ : ThetaSel}











/-- The coefficients restricted to `p ∣ ab`. -/
noncomputable def divCoeff (p : ℕ) (γ : ℕ × ℕ → ℂ) (x : ℕ × ℕ) : ℂ := by
  classical
  exact if p ∣ x.1 * x.2 then γ x else 0









end Young.Hybrid


