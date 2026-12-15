-- Prove2me | Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
-- name    : Young_Hybrid_HybridSieve
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:25:36.336166+00:00
-- url     : https://prove2.me/theorems/2bd09928-7b28-504c-abde-7de2de693a5c
-- title:
--   Young hybrid large sieve: HybridSieve definitions
-- statement:
--   Definitions for module `HybridSieve` of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358.
--
--   This bundle declares:
--
--   - `Young.Hybrid.famSum`: $\sum _{q \le  Q, (q,k)=1} (q/\varphi (q)) \sum *_{\chi  mod q} \sum _{\theta  mod k} f(q, \chi , \theta )$.
--   - `Young.Hybrid.gw`: The Gaussian weight $e^{-a(x - log n)^2}$.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b9d9c892bce11f252b6192f50257446213319f31/Young/Young/Hybrid/HybridSieve.lean

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Mathlib

/-!
# The hybrid large sieve for the family `χθ`

`∫_{−T}^{T} ∑_{q ≤ Q, (q,k)=1} (q/φ(q)) ∑*_{χ mod q} ∑_{θ mod k} |∑_{n ≤ N} c_n χθ(n) n^{it}|² dt
   ≪ (1 + log T) (Q²kT + N) ∑ |c_n|²`

(`hybridLargeSieve`). The proof: the Gaussian form of Gallagher's lemma (`kernel_identity`) turns the
`t`-integral into an `x`-integral of sums `∑_n c_n χθ(n) e^{−a(x − log n)²}`; for each `x` the terms
with `|x − log n| ≤ h` lie in an interval of length `≪ hN` and get the large sieve for the family
(`largeSieve_family`) with that length, and the others are damped by `e^{−a h²}`.
-/

open Finset ElliottHalberstam MeasureTheory

namespace Young.Hybrid

/-! ### Sums over the family -/

open scoped Classical in
/-- `∑_{q ≤ Q, (q,k)=1} (q/φ(q)) ∑*_{χ mod q} ∑_{θ mod k} f(q, χ, θ)`. -/
noncomputable def famSum (Q k : ℕ)
    (f : (q : ℕ) → DirichletCharacter ℂ q → DirichletCharacter ℂ k → ℝ) : ℝ :=
  ∑ q ∈ (Icc 1 Q).filter (fun q ↦ Nat.Coprime q k), (q : ℝ) / q.totient *
    ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive, ∑ θ : DirichletCharacter ℂ k, f q χ θ

variable {Q k : ℕ}













/-! ### The large sieve for coefficients supported in an interval -/



/-! ### The pointwise bound in `x` -/

/-- The Gaussian weight `e^{−a(x − log n)²}`. -/
noncomputable def gw (a x : ℝ) (n : ℕ) : ℝ := Real.exp (-a * (x - Real.log n) ^ 2)











/-! ### Integrating over `x` -/

















/-! ### The hybrid large sieve -/



end Young.Hybrid


