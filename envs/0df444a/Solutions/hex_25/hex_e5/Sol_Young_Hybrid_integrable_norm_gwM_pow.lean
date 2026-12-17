-- Prove2me | solution 1 for Young.Hybrid.integrable_norm_gwM_pow
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T17:13:21.431322+00:00
-- url     : https://prove2.me/submissions/4be4a891-da81-4ce0-a617-0c6cb9ed2fdf

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_21.hex_9f.Def_Young_Hybrid_ArchSep
import Definitions.hex_d3.hex_d8.Def_Young_Hybrid_Bootstrap
import Definitions.hex_11.hex_ba.Def_Young_Hybrid_CharPairs
import Definitions.hex_f6.hex_9b.Def_Young_Hybrid_Characters
import Definitions.hex_24.hex_2e.Def_Young_Hybrid_Delta2
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_47.hex_ec.Def_Young_Hybrid_DualExpand
import Definitions.hex_26.hex_2b.Def_Young_Hybrid_DualMobius
import Definitions.hex_9f.hex_8c.Def_Young_Hybrid_DualShift
import Definitions.hex_d8.hex_6e.Def_Young_Hybrid_DualSum
import Definitions.hex_36.hex_b3.Def_Young_Hybrid_Duality
import Definitions.hex_54.hex_ab.Def_Young_Hybrid_E2Help
import Definitions.hex_d3.hex_4e.Def_Young_Hybrid_E2Int
import Definitions.hex_64.hex_88.Def_Young_Hybrid_ElemMellin
import Definitions.hex_31.hex_e1.Def_Young_Hybrid_FEPair
import Definitions.hex_94.hex_be.Def_Young_Hybrid_GammaDeriv
import Definitions.hex_eb.hex_58.Def_Young_Hybrid_GammaFactor
import Definitions.hex_62.hex_ba.Def_Young_Hybrid_GammaRatio
import Definitions.hex_9d.hex_4e.Def_Young_Hybrid_GaussWeight
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_e5.hex_2e.Def_Young_Hybrid_LFunGrowth
import Definitions.hex_ca.hex_40.Def_Young_Hybrid_Lemma54
import Definitions.hex_12.hex_13.Def_Young_Hybrid_MonoN
import Definitions.hex_a5.hex_02.Def_Young_Hybrid_MonoQ
import Definitions.hex_e3.hex_27.Def_Young_Hybrid_Norm
import Definitions.hex_1d.hex_4b.Def_Young_Hybrid_PairDecomp
import Definitions.hex_3a.hex_80.Def_Young_Hybrid_PairSplit
import Definitions.hex_40.hex_81.Def_Young_Hybrid_PrimDetect
import Definitions.hex_0f.hex_e8.Def_Young_Hybrid_PrimeBlock
import Definitions.hex_e4.hex_f5.Def_Young_Hybrid_QSplit
import Definitions.hex_0d.hex_34.Def_Young_Hybrid_Reduction
import Definitions.hex_a6.hex_fc.Def_Young_Hybrid_SepE2
import Definitions.hex_df.hex_77.Def_Young_Hybrid_SepLine
import Definitions.hex_15.hex_c1.Def_Young_Hybrid_SepPair
import Definitions.hex_ae.hex_c4.Def_Young_Hybrid_SepTools
import Definitions.hex_26.hex_94.Def_Young_Hybrid_Separation
import Definitions.hex_f1.hex_dd.Def_Young_Hybrid_SmoothWeight
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Theorems.hex_a3.hex_18.Thm_Young_Hybrid_continuous_gwM_line
import Theorems.hex_bb.hex_bb.Thm_Young_Hybrid_integrable_of_decay_g
import Theorems.hex_96.hex_87.Thm_Young_Hybrid_norm_gwM_mul_pow_le
import Mathlib

/-!
# Helpers for the shifted-line bilinear bound (Theorem 1.5, stage E2)

Bounds and continuity of the integrand `e2Int`, the side factors `a^{1-2s} ∏_{p | a} (1 - p^{2s-2})`
(`sideA`), `ζ(2 - 2s)` on the line, and the Fourier transform of the localized gamma factor.
-/

open Complex MeasureTheory Finset
open scoped FourierTransform ContDiff

namespace Young.Hybrid















/-! ### The integrand `e2Int` -/









end Young.Hybrid



open Complex MeasureTheory Finset
open scoped FourierTransform ContDiff
open Young
open Young.Hybrid

theorem solution (ε : ℝ) (n : ℕ) :
    Integrable fun y : ℝ ↦ ‖gwM (lineS ε y)‖ * (1 + |y|) ^ n := by
  obtain ⟨C, hC, hb⟩ := norm_gwM_mul_pow_le (n + 2) |1 - ε|
  have hg : Continuous fun y : ℝ ↦ gwM (lineS ε y) * (((1 + |y|) ^ n : ℝ) : ℂ) :=
    (continuous_gwM_line (1 - ε)).mul (by fun_prop)
  have := (integrable_of_decay_g hg (K := C) (p := 2) le_rfl fun y ↦ by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_assoc, ← pow_add]
    exact hb (1 - ε) y le_rfl).norm
  refine this.congr (Filter.Eventually.of_forall fun y ↦ ?_)
  simp only
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
