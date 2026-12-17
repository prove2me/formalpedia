-- Prove2me | solution 1 for Young.Hybrid.norm_copInd_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:26:57.995078+00:00
-- url     : https://prove2.me/submissions/3a5f6e9a-08b6-4cd4-bd7e-ab82f015ef59

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_64.hex_88.Def_Young_Hybrid_ElemMellin
import Definitions.hex_eb.hex_58.Def_Young_Hybrid_GammaFactor
import Definitions.hex_62.hex_ba.Def_Young_Hybrid_GammaRatio
import Definitions.hex_9d.hex_4e.Def_Young_Hybrid_GaussWeight
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_e5.hex_2e.Def_Young_Hybrid_LFunGrowth
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Mathlib

/-!
# The sum over `g` on the elementary side (Theorem 1.5, stage D)

For `m ≥ 1`, `X > 0` and `0 < ε < 1/2`:
`Σ_{g ≥ 1, (g, m) = 1} w(g²/X) = w̃(1/2) X^{1/2} ∏_{p | m}(1 - 1/p) / 2
  + (1/2π) ∫ w̃(ε + it) X^{ε+it} L(2(ε + it), χ₀) dt` (`gsum_mellin`),

with `χ₀` the trivial character mod `m`, so `L(2s, χ₀) = ζ(2s) ∏_{p | m}(1 - p^{-2s})`.
Mellin inversion (`lgw_sum_inversion`) on `Re s = 1`, then `gauss_shift` past the pole at
`s = 1/2`, using that `(s - 1) L(s, χ₀)` is entire (`LFunctionTrivChar₁`).
-/

open Complex MeasureTheory

namespace Young.Hybrid











end Young.Hybrid



open Complex MeasureTheory
open Young
open Young.Hybrid

theorem solution (m n : ℕ) : ‖copInd m n‖ ≤ 1 := by
  unfold copInd; split_ifs <;> simp
