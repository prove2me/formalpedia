-- Prove2me | Definitions.hex_0f.hex_e8.Def_Young_Hybrid_PrimeBlock
-- name    : Young_Hybrid_PrimeBlock
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:25:12.469577+00:00
-- url     : https://prove2.me/theorems/0fe825ff-e3e4-548d-8f8f-98050ba85156
-- title:
--   Young hybrid large sieve: PrimeBlock definitions
-- statement:
--   Definitions for module `PrimeBlock` of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358.
--
--   This bundle declares:
--
--   - `Young.Hybrid.primeBlock`: The primes $p \in  (P, 8P]$ with $p \nmid  k$.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b9d9c892bce11f252b6192f50257446213319f31/Young/Young/Hybrid/PrimeBlock.lean

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Mathlib

/-!
# Many primes in `(P, 8P]` not dividing `k`

From Chebyshev's bounds in Mathlib (`Chebyshev.theta_ge'`, `Chebyshev.theta_le_log4_mul_x`):
for `P ≥ 2^20`, the primes `p ∈ (P, 8P]` with `p ∤ k` satisfy
`#{p} · log P ≥ (P - log k)/2` (`card_primeBlock_mul_log_ge`).
-/

open Finset Real

namespace Young.Hybrid

/-- The primes `p ∈ (P, 8P]` with `p ∤ k`. -/
noncomputable def primeBlock (P : ℝ) (k : ℕ) : Finset ℕ :=
  (Ioc ⌊P⌋₊ ⌊8 * P⌋₊).filter fun p ↦ p.Prime ∧ ¬ p ∣ k











end Young.Hybrid


