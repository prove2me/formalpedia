-- Prove2me | Definitions.hex_ea.hex_5b.Def_Young_Hybrid_BilBlocks
-- name    : Young_Hybrid_BilBlocks
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T15:53:06.794539+00:00
-- url     : https://prove2.me/theorems/ea5b2a84-6ad3-578f-adb9-d1cded5e08bb
-- title:
--   Young hybrid large sieve: BilBlocks definitions
-- statement:
--   Definitions for module `BilBlocks` of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358.
--
--   This bundle declares:
--
--   - `Young.Hybrid.hat`: The hat function $max(0, 1 - |t/T' - m|)$.
--   - `Young.Hybrid.blk`: The block $[(m-1)T', (m+1)T']$.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/BilBlocks.lean

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_dd.hex_26.Def_Young_Hybrid_BilCalc
import Mathlib

set_option maxHeartbeats 10000000

/-!
# Localizing a bilinear bound to `t`-blocks (Theorem 1.5, stage E2)

If `K(j₁, t₁, j₂, t₂) = 0` for `|t₁ - t₂| > 2T'`, then a bilinear bound for coefficients supported
on blocks `[(m-1)T', (m+1)T']` with `|m₁ - m₂| ≤ 4` gives one for all coefficients, with a factor 9
(`bilBound_of_blocks`). The blocks come from the hat functions `hat T' m`, which form a partition of
unity.
-/

open Finset MeasureTheory
open scoped ComplexConjugate

namespace Young.Hybrid

/-- The hat function `max(0, 1 - |t/T' - m|)`. -/
noncomputable def hat (T' : ℝ) (m : ℤ) (t : ℝ) : ℝ := max 0 (1 - |t / T' - m|)















variable {ι ι₁ ι₂ : Type*}



variable {J₁ : Finset ι₁} {J₂ : Finset ι₂}









/-- The block `[(m-1)T', (m+1)T']`. -/
def blk (T' : ℝ) (m : ℤ) : Set ℝ := Set.Icc ((m - 1) * T') ((m + 1) * T')









end Young.Hybrid


