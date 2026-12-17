-- Prove2me | Definitions.hex_bd.hex_fd.Def_Young_Hybrid_DyadicPartition
-- name    : Young_Hybrid_DyadicPartition
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T15:52:59.791156+00:00
-- url     : https://prove2.me/theorems/bdfd44ee-7048-5f16-b6db-7099054f0d1b
-- title:
--   Young hybrid large sieve: DyadicPartition definitions
-- statement:
--   Definitions for module `DyadicPartition` of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358.
--
--   This bundle declares:
--
--   - `Young.Hybrid.rhoCut`: $\rho (x) = smoothTransition(2 - x)$.
--   - `Young.Hybrid.omega0`: The dyadic bump $ω_0(x) = \rho (x) - \rho (2x)$.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/DyadicPartition.lean

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_26.hex_94.Def_Young_Hybrid_Separation
import Mathlib

/-!
# A smooth dyadic partition of unity (blueprint, Prop. 5.5, Step 5)

`ω₀(x) = ρ(x) − ρ(2x)` with `ρ(x) = smoothTransition(2 − x)`, which is `1` for `x ≤ 1` and `0`
for `x ≥ 2`. Then `ω₀` is smooth with `tsupport ω₀ ⊆ [1/2, 2]` (`tsupport_omega0`), and the
dyadic sum telescopes: `∑_{j ≤ J+1} ω₀(2x/2^j) = 1` for `1/2 ≤ x ≤ 2^J` (`sum_omega0_eq_one`).
In `S_∞` it splits `D = m₁ − m₂` and `m₂` into dyadic ranges `V = 2^j/2` (the paper's `1 < V`
misses `D = 1`; starting at `V = 1/2` fixes it).
-/

open Finset
open scoped ContDiff

namespace Young.Hybrid

/-- `ρ(x) = smoothTransition(2 − x)`. -/
noncomputable def rhoCut (x : ℝ) : ℝ := Real.smoothTransition (2 - x)

/-- The dyadic bump `ω₀(x) = ρ(x) − ρ(2x)`. -/
noncomputable def omega0 (x : ℝ) : ℝ := rhoCut x - rhoCut (2 * x)















end Young.Hybrid


