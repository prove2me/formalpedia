-- Prove2me | Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
-- name    : Young_Hybrid_Gaussian
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:25:12.443879+00:00
-- url     : https://prove2.me/theorems/d9514eb4-da03-5f99-a9c9-0dddff036ee1
-- title:
--   Young hybrid large sieve: Gaussian definitions
-- statement:
--   Definitions for module `Gaussian` of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358.
--
--   This bundle declares:
--
--   - `Young.Hybrid.expSum`: $S(t) = \sum _n d_n e^{i t \lambda _n}$.
--   - `Young.Hybrid.gaussSum'`: $G(x) = \sum _n d_n e^{-a (x - \lambda _n)^2}$.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b9d9c892bce11f252b6192f50257446213319f31/Young/Young/Hybrid/Gaussian.lean

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Mathlib

/-!
# A Gaussian form of Gallagher's lemma

For a finite sum `S(t) = ∑_n d_n e^{i t λ_n}` and `T > 0`,

`∫ e^{−π t²/T²} |S(t)|² dt = (T²/π) ∫ |∑_n d_n e^{−a (x − λ_n)²}|² dx`,  `a = T²/(2π)`

(`kernel_identity`). Both sides equal `T ∑_{m,n} d_m \bar d_n e^{−T²(λ_m − λ_n)²/(4π)}`. This turns
the mean square of `S` over `|t| ≤ T` into a mean square, over `x`, of sums whose coefficients
are concentrated on `|λ_n − x| ≲ 1/T`. It replaces Gallagher's lemma (which needs Plancherel
for step functions) in the proof of the hybrid large sieve.
-/

open Complex MeasureTheory Finset

namespace Young.Hybrid





/-! ### The identity -/

section identity

variable (s : Finset ℕ) (d : ℕ → ℂ) (lam : ℕ → ℝ)

/-- `S(t) = ∑_n d_n e^{i t λ_n}`. -/
noncomputable def expSum (t : ℝ) : ℂ := ∑ n ∈ s, d n * cexp ((t * lam n : ℝ) * I)

/-- `G(x) = ∑_n d_n e^{−a (x − λ_n)²}`. -/
noncomputable def gaussSum' (a x : ℝ) : ℂ :=
  ∑ n ∈ s, d n * ((Real.exp (-a * (x - lam n) ^ 2) : ℝ) : ℂ)













end identity

end Young.Hybrid


