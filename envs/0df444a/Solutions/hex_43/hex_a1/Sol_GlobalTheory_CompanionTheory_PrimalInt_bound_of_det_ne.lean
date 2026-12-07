-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PrimalInt.bound_of_det_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T15:06:29.329143+00:00
-- url     : https://prove2.me/submissions/f5428aaa-105f-42d9-8f04-5337b79ea002

import Mathlib
import Definitions.hex_94.hex_ed.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealGammaLimits_ComplexMatrixMajorantIntegrable
import Definitions.hex_cd.hex_6f.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealSharpBounds_Bounds
import Definitions.hex_56.hex_80.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MeasurableRealWhittakerInverse
import Definitions.hex_d2.hex_ee.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MeasurableUnipotentFourierIntegral
import Definitions.hex_d8.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ValMeasurableEmbedding
import Definitions.hex_0e.hex_11.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PrimitiveIntegralBoundOfParts
import Theorems.hex_a9.hex_63.Thm_GlobalTheory_CompanionTheory_PrimalInt_det_power
import Theorems.hex_a0.hex_95.Thm_GroundTheory_Automorphic_Spherical_DomLE_trans
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory
open Ad3 Ad3.LR Ad3.LR.C Ad3.LR.B
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PrimalInt
namespace GlobalTheory.CompanionTheory.PrimalInt
theorem _root_.solution (N : ℕ) (C K σ I E A c2 c1 nh : ℝ) (hA : 0 < A) (hc : 0 ≤ c2)
    (hnh : 0 ≤ nh) (hc1 : 1 ≤ c1) (hE : 0 ≤ E) (hK : 0 ≤ K)
    (hI : I ≤ K * A⁻¹ / ((1 + nh) ^ N * (1 + E) ^ N)) (hI0 : 0 ≤ I)
    (hcE : c1 ≤ 2 * (1 + E)) :
    I * A ^ (-(1 : ℝ) / 2) * (C * A⁻¹ ^ (1 / 2 - σ) * (c2 / A ^ 2) ^ ((2 * σ - 1) / 2)) ≤
      (|C| * K * 2 ^ N) * (A ^ (-1 - σ) * c2 ^ ((2 * σ - 1) / 2) / ((1 + nh) ^ N * c1 ^ N)) := by
  have hpow := det_power A c2 σ hA hc
  have hAs : A ^ (-1 - σ) = A⁻¹ * A ^ (-σ) := by
    rw [sub_eq_add_neg, Real.rpow_add hA, Real.rpow_neg_one]
  have hP : 0 ≤ A ^ (-σ) * c2 ^ ((2 * σ - 1) / 2) :=
    mul_nonneg (Real.rpow_nonneg hA.le _) (Real.rpow_nonneg hc _)
  have hL : I * A ^ (-(1 : ℝ) / 2) * (C * A⁻¹ ^ (1 / 2 - σ) * (c2 / A ^ 2) ^ ((2 * σ - 1) / 2)) =
      C * I * (A ^ (-σ) * c2 ^ ((2 * σ - 1) / 2)) := by
    rw [← hpow]
    ring
  have hden : 1 / (1 + E) ^ N ≤ 2 ^ N / c1 ^ N := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← mul_pow]
    exact pow_le_pow_left₀ (by linarith) hcE N
  have hI2 : I ≤ K * A⁻¹ * 2 ^ N / ((1 + nh) ^ N * c1 ^ N) := by
    refine hI.trans ?_
    have hn : 0 ≤ K * A⁻¹ / (1 + nh) ^ N := by positivity
    calc K * A⁻¹ / ((1 + nh) ^ N * (1 + E) ^ N)
        = K * A⁻¹ / (1 + nh) ^ N * (1 / (1 + E) ^ N) := by
          rw [div_mul_div_comm, mul_one]
      _ ≤ K * A⁻¹ / (1 + nh) ^ N * (2 ^ N / c1 ^ N) := mul_le_mul_of_nonneg_left hden hn
      _ = K * A⁻¹ * 2 ^ N / ((1 + nh) ^ N * c1 ^ N) := by rw [div_mul_div_comm]
  rw [hL, hAs]
  calc C * I * (A ^ (-σ) * c2 ^ ((2 * σ - 1) / 2))
      ≤ |C| * I * (A ^ (-σ) * c2 ^ ((2 * σ - 1) / 2)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C) hI0) hP
    _ ≤ |C| * (K * A⁻¹ * 2 ^ N / ((1 + nh) ^ N * c1 ^ N)) *
          (A ^ (-σ) * c2 ^ ((2 * σ - 1) / 2)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hI2 (abs_nonneg C)) hP
    _ = _ := by ring
end GlobalTheory.CompanionTheory.PrimalInt
