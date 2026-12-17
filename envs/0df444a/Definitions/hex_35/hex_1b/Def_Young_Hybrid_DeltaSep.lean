-- Prove2me | Definitions.hex_35.hex_1b.Def_Young_Hybrid_DeltaSep
-- name    : Young_Hybrid_DeltaSep
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T15:52:58.295497+00:00
-- url     : https://prove2.me/theorems/351b9d94-8652-5182-8782-15679d8fabf4
-- title:
--   Young hybrid large sieve: DeltaSep definitions
-- statement:
--   Definitions for module `DeltaSep` of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358.
--
--   This bundle declares:
--
--   - `Young.Hybrid.deltaLoc`: The local factor of $\delta ^{(c)}$: $1$ at $p \mid  c$, $(1 - p^{-s}) e_p(s)^{-1}$ otherwise.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/DeltaSep.lean

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Mathlib

/-!
# Separating the `δ`-factor (blueprint, Prop. 5.3, shifted integral)

In the shifted integral of `S_{≤Y}` the pair `(x, y)` enters `Z_{c, kg}` through
`δ_{kg}^{(c)}(s)` with `g = x₁x₂y₁y₂`. This factor depends only on the primes of `kg`, which are
those of `a = k x₁x₂` together with those of `b = k y₁y₂`. Inclusion–exclusion on the common
primes separates it:
`δ_{kg} = δ_a δ_b Σ_{T ⊆ P(a) ∩ P(b)} ∏_{p ∈ T} (δ_p⁻¹ − 1)` (`deltaFac_sep`).
Each summand factors into an `x`-part times a `y`-part, since `T ⊆ P(a) ∩ P(b)` iff `T ⊆ P(a)`
and `T ⊆ P(b)`. This replaces the gcd parametrisation that the paper uses at this point.
-/

open Finset

namespace Young.Hybrid



/-- The local factor of `δ^{(c)}`: `1` at `p ∣ c`, `(1 − p^{−s}) e_p(s)⁻¹` otherwise. -/
noncomputable def deltaLoc (c : ℕ) (s : ℂ) (p : ℕ) : ℂ :=
  if p ∣ c then 1 else (1 - (p : ℂ) ^ (-s)) * (eFac p s)⁻¹















end Young.Hybrid


