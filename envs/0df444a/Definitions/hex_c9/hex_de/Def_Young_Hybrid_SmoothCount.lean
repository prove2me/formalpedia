-- Prove2me | Definitions.hex_c9.hex_de.Def_Young_Hybrid_SmoothCount
-- name    : Young_Hybrid_SmoothCount
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:25:13.564028+00:00
-- url     : https://prove2.me/theorems/c9dec150-9a32-5097-af42-79039e9f2afb
-- title:
--   Young hybrid large sieve: SmoothCount definitions
-- statement:
--   Definitions for module `SmoothCount` of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358.
--
--   This bundle declares:
--
--   - `Young.Hybrid.rpowNegHom`: $n \mapsto  n^{-\varepsilon }$ as a completely multiplicative function.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b9d9c892bce11f252b6192f50257446213319f31/Young/Young/Hybrid/SmoothCount.lean

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Mathlib

/-!
# Counting smooth numbers: `#{n ≤ X : n ∣ m^∞} ≪_ε (Xm)^ε`

`card_smooth_le_rpow`: for every `ε > 0` there is `C` with
`#{1 ≤ n ≤ X : every prime factor of n divides m} ≤ C X^ε m^ε`.

This is Rankin's trick: the count is at most `∑ (X/n)^ε ≤ X^ε ∏_{p ∣ m} (1 - p^{-ε})⁻¹`
(Mathlib's Euler product over `factoredNumbers`), and a local factor is at most `p^ε` when
`p^ε ≥ 2` and at most `(1 - 2^{-ε})⁻¹ p^ε` otherwise; there are at most `2^{1/ε} + 1` primes of
the second kind.

In the blueprint this bounds the multiplicity of the gcd parametrization (the paper's (5.18)
holds with a factor `N^ε`) and the number of `r₀ ∣ (kg₁g₂)^∞` and `r_g ∣ (g₁g₂)^∞`.
-/

open Finset Real

namespace Young.Hybrid

/-- `n ↦ n^{-ε}` as a completely multiplicative function. -/
noncomputable def rpowNegHom (ε : ℝ) : ℕ →* ℝ where
  toFun n := (n : ℝ) ^ (-ε)
  map_one' := by simp
  map_mul' a b := by
    push_cast
    exact mul_rpow (Nat.cast_nonneg a) (Nat.cast_nonneg b)











end Young.Hybrid


