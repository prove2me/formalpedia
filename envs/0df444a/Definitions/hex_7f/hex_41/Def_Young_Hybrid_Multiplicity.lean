-- Prove2me | Definitions.hex_7f.hex_41.Def_Young_Hybrid_Multiplicity
-- name    : Young_Hybrid_Multiplicity
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T15:53:27.229067+00:00
-- url     : https://prove2.me/theorems/7f41e8d1-3527-5200-8cf1-0f56422dc961
-- title:
--   Young hybrid large sieve: Multiplicity definitions
-- statement:
--   Definitions for module `Multiplicity` of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358.
--
--   This bundle declares:
--
--   - `Young.Hybrid.rpowNeg`: $d \mapsto  d^{-\varepsilon }$ as a multiplicative arithmetic function.
--   - `Young.Hybrid.sp`: The $n$-smooth part of $m$: the primes of $m$ that divide $n$.
--   - `Young.Hybrid.smoothSet`: The $n$-smooth numbers in $[1, Q]$.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/Multiplicity.lean

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_e4.hex_f5.Def_Young_Hybrid_QSplit
import Mathlib

/-!
# Multiplicity of the outer tuples (Theorem 1.5, stage C: (4.25))

For a fixed modulus `q₁`, the outer tuple `outer q₁ q₂` depends only on the `q₁`-smooth part of
`q₂` (`outer_eq_sp`). So the number of outer tuples met as `q₂` runs over `[1, Q]` is at most
the number of `q₁`-smooth `g ≤ Q`, which is `≪_ε (q₁ Q)^ε` by Rankin's trick
(`card_smooth_le`): `#{g ≤ Q} ≤ Q^ε Σ_{g | q₁^Q} g^{-ε} = Q^ε ∏_{p | q₁} Σ_e p^{-eε}`.
-/

open Finset Real

namespace Young.Hybrid

/-! ### Rankin's trick -/

/-- `d ↦ d^{-ε}` as a multiplicative arithmetic function. -/
noncomputable def rpowNeg (ε : ℝ) : ArithmeticFunction ℝ :=
  ⟨fun d ↦ if d = 0 then 0 else (d : ℝ) ^ (-ε), by simp⟩













/-! ### The outer tuple depends only on smooth parts -/

/-- The `n`-smooth part of `m`: the primes of `m` that divide `n`. -/
noncomputable def sp (n m : ℕ) : ℕ := fpart m fun p ↦ 0 < n.factorization p













/-- The `n`-smooth numbers in `[1, Q]`. -/
def smoothSet (n Q : ℕ) : Finset ℕ := (Icc 1 Q).filter fun g ↦ g.primeFactors ⊆ n.primeFactors











end Young.Hybrid


