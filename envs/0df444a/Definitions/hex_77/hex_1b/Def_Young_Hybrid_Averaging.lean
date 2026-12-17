-- Prove2me | Definitions.hex_77.hex_1b.Def_Young_Hybrid_Averaging
-- name    : Young_Hybrid_Averaging
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T15:44:21.567574+00:00
-- url     : https://prove2.me/theorems/771bcd4d-cf3e-50b1-9151-4ce26b3c5633
-- title:
--   Young hybrid large sieve: Averaging definitions
-- statement:
--   Definitions for module `Averaging` of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358.
--
--   This bundle declares:
--
--   - `Young.Hybrid.envW`: The envelope $(1 + |t|/s)^{-2}$.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/Averaging.lean

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Mathlib

/-!
# Averaging a block-bounded function against a decaying envelope (blueprint, Prop. 5.5 Step 8)

If `G ≥ 0` is continuous and `∫_a^{a+s} G ≤ D` for every `a`, then
`∫ G(t) (1 + |t|/s)^{-2} dt ≤ 4D` (`integral_env_le`). In `S_∞` this is what turns the separation
frequency `τ` into the gain `T/U`: the `τ`-average of `w(|t − τ|/T)` is `≪ (T/U)(1 + |t|/U)^{-2}`.
-/

open Finset MeasureTheory Filter Topology

namespace Young.Hybrid

/-- The envelope `(1 + |t|/s)^{-2}`. -/
noncomputable def envW (s t : ℝ) : ℝ := ((1 + |t| / s) ^ 2)⁻¹





















end Young.Hybrid


