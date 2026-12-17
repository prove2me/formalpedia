-- Prove2me | solution 1 for Young.Hybrid.summable_lgw_pairs
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T17:28:06.274833+00:00
-- url     : https://prove2.me/submissions/7b671911-eaf4-43c6-bbad-227dec41d12d

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_21.hex_9f.Def_Young_Hybrid_ArchSep
import Definitions.hex_ea.hex_5b.Def_Young_Hybrid_BilBlocks
import Definitions.hex_dd.hex_26.Def_Young_Hybrid_BilCalc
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
import Definitions.hex_8d.hex_5f.Def_Young_Hybrid_E1Fam
import Definitions.hex_67.hex_68.Def_Young_Hybrid_E2Fam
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
import Definitions.hex_f9.hex_77.Def_Young_Hybrid_SepCore
import Definitions.hex_a6.hex_fc.Def_Young_Hybrid_SepE2
import Definitions.hex_df.hex_77.Def_Young_Hybrid_SepLine
import Definitions.hex_15.hex_c1.Def_Young_Hybrid_SepPair
import Definitions.hex_ae.hex_c4.Def_Young_Hybrid_SepTools
import Definitions.hex_26.hex_94.Def_Young_Hybrid_Separation
import Definitions.hex_f1.hex_dd.Def_Young_Hybrid_SmoothWeight
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2c.hex_b4.Def_Young_Hybrid_Tail
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Theorems.hex_12.hex_ed.Thm_Young_Hybrid_gwC_pos
import Theorems.hex_fb.hex_b8.Thm_Young_Hybrid_lgw_pos
import Mathlib

/-!
# The tail of the pair-kernel split (Theorem 1.5, stage E2)

The tail `Σ_{t₁,t₂} c(t₁, t₂) Σ'_{x_c > Y_t} pairCoef W_{-ε}(x_c)` of `pairKernel_split` is
continuous in `u` (it is the pair kernel minus continuous pieces, `continuous_tailPair`), and each
`(t₁, t₂)`-piece is `≪ 4^{ω(M)} N^{-A} q^{1+2A} (1+|u|)^{1+2A} Y_t^{-(A-1/2)}` (`norm_tailPiece_le`).
-/

open Complex MeasureTheory Finset

namespace Young.Hybrid

/-! ### Continuity of the pair kernel -/

theorem exp_neg_log_sq_le {y : ℝ} (hy : 0 < y) :
    Real.exp (-(Real.log y ^ 2)) ≤ Real.exp 1 * y ^ (-(2 : ℝ)) := by
  rw [Real.rpow_neg hy.le, Real.rpow_two, ← Real.exp_log (pow_pos hy 2), ← Real.exp_neg,
    ← Real.exp_add, Real.exp_le_exp, Real.log_pow]
  push_cast
  nlinarith [sq_nonneg (Real.log y - 1)]





/-! ### The tail as a continuous function -/











/-! ### The size of a tail piece -/









end Young.Hybrid



open Complex MeasureTheory Finset
open Young
open Young.Hybrid

theorem solution {N : ℝ} (hN : 0 < N) :
    Summable fun i : ℕ × ℕ ↦ lgw ((((i.1 + 1 : ℕ) : ℝ) * ((i.2 + 1 : ℕ) : ℝ)) / N) := by
  have hb : Summable fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ)) ^ (-(2 : ℝ)) :=
    (summable_nat_add_iff 1).2 (Real.summable_nat_rpow.2 (by norm_num))
  have hp := (hb.mul_of_nonneg hb (fun _ ↦ by positivity) (fun _ ↦ by positivity)).mul_left
    (gwC * Real.exp 1 * N ^ 2)
  refine hp.of_nonneg_of_le (fun _ ↦ (lgw_pos _).le) fun i ↦ ?_
  have h1 : (0 : ℝ) < ((i.1 + 1 : ℕ) : ℝ) * ((i.2 + 1 : ℕ) : ℝ) := by positivity
  unfold lgw
  have := exp_neg_log_sq_le (div_pos h1 hN)
  rw [Real.div_rpow h1.le hN.le, Real.mul_rpow (by positivity) (by positivity)] at this
  have e : N ^ (-(2 : ℝ)) = (N ^ 2)⁻¹ := by rw [Real.rpow_neg hN.le, Real.rpow_two]
  rw [e, div_inv_eq_mul] at this
  calc gwC * Real.exp (-(Real.log ((((i.1 + 1 : ℕ) : ℝ) * ((i.2 + 1 : ℕ) : ℝ)) / N) ^ 2))
      ≤ gwC * (Real.exp 1 * ((((i.1 + 1 : ℕ) : ℝ) ^ (-(2 : ℝ)) *
          (((i.2 + 1 : ℕ) : ℝ)) ^ (-(2 : ℝ))) * N ^ 2)) :=
        mul_le_mul_of_nonneg_left this gwC_pos.le
    _ = _ := by ring
